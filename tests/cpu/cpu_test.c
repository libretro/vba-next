/* Test of the CPU in gba.c on its own: the flags of additions and subtractions,
 * changes between ARM and Thumb, and jumps to anywhere in memory.
 *
 *   make check
 *   make SANITIZER=address,undefined check */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../../src/gba.c"

/* What gba.c takes from the frontend */
uint8_t libretro_save_buf[0x20000 + 0x2000];
void systemDrawScreen(void) { }
void systemMessage(const char *fmt, ...) { (void)fmt; }
void systemOnWriteDataToSoundBuffer(int16_t *data, int length)
{
   (void)data;
   (void)length;
}

#define CODE 0x03000000

static int failed = 0;

static void result(const char *name, int ok)
{
   printf("%s %s\n", ok ? "ok  " : "FAIL", name);
   if (!ok)
      failed++;
}

static void start(uint32_t pc, bool arm)
{
   armState = arm;
   bus.armNextPC = pc;
   if (arm)
   {
      ARM_PREFETCH;
      bus.reg[15].I = pc + 4;
   }
   else
   {
      THUMB_PREFETCH;
      bus.reg[15].I = pc + 2;
   }
   bus.busPrefetchCount = 0;
}

/* Runs for a time, or a single instruction for 1 */
static void run(int ticks)
{
   cpuTotalTicks = 0;
   cpuNextEvent = ticks;
   while (cpuTotalTicks < ticks)
   {
      if (armState)
         armExecute();
      else
         thumbExecute();
   }
}

/* Runs an instruction on r0 and r1, with the result in r0, and compares it and
 * the flags with the 33 bits that the operation gives. A subtraction adds the
 * complement, and a 1 that comes from the carry if it takes it. */
static int check_flags(uint32_t opcode, bool arm, bool sub, bool carries)
{
   static const uint32_t values[] = {
      0, 1, 2, 0x7FFFFFFE, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFE,
      0xFFFFFFFF, 0x12345678, 0xEDCBA987, 0x55555555, 0xAAAAAAAA
   };
   const int count = sizeof(values) / sizeof(values[0]);
   int i, j, carry;

   for (i = 0; i < count; i++)
      for (j = 0; j < count; j++)
         for (carry = 0; carry < 2; carry++)
         {
            const uint32_t a = values[i];
            const uint32_t b = sub ? ~values[j] : values[j];
            const uint32_t in = carries ? carry : sub;
            const uint32_t low = (a & 0xFFFF) + (b & 0xFFFF) + in;
            const uint32_t high = (a >> 16) + (b >> 16) + (low >> 16);
            const uint32_t res = (high << 16) | (low & 0xFFFF);

            if (arm)
               WRITE32LE(internalRAM, opcode);
            else
               WRITE16LE(internalRAM, opcode);
            bus.reg[0].I = a;
            bus.reg[1].I = values[j];
            C_FLAG = carry != 0;
            start(CODE, arm);
            run(1);
            if (bus.reg[0].I != res || (N_FLAG != 0) != (res >> 31) ||
                  (Z_FLAG != 0) != (res == 0) || (C_FLAG != 0) != (high >> 16) ||
                  (V_FLAG != 0) != (((a ^ res) & (b ^ res)) >> 31))
               return 0;
         }
   return 1;
}

/* Runs a Thumb instruction that loads from r1 + r2 or from SP */
static int thumb_ticks(uint32_t pc, uint16_t opcode, uint32_t address)
{
   if (pc >> 24 == 8)
      WRITE16LE(&rom[pc & 0xFFFFFF], opcode);
   else
      WRITE16LE(&internalRAM[pc & 0x7FFF], opcode);
   bus.reg[1].I = address;
   bus.reg[2].I = 0;
   bus.reg[13].I = address;
   start(pc, false);
   run(1);
   return cpuTotalTicks;
}

static int arm_ticks(uint32_t opcode)
{
   WRITE32LE(internalRAM, opcode);
   bus.reg[1].I = 0x02000000;
   start(CODE, true);
   run(1);
   return cpuTotalTicks;
}

/* Runs a loop until an event at some time, with and without skipping its rounds.
 * Both have to end in the same state at the same time. Returns 1 if rounds were
 * skipped, 0 if not, and -1 if there is a difference. */
static int skips(const uint32_t *code, int words, bool arm, int ticks)
{
   uint32_t reg[2][16];
   int time[2], flags[2], prefetch[2];
   int skipped = 0;
   int i, skip;

   for (skip = 0; skip < 2; skip++)
   {
      for (i = 0; i < words; i++)
         WRITE32LE(&internalRAM[i * 4], code[i]);
      for (i = 0; i < 15; i++)
         bus.reg[i].I = 0;
      bus.reg[0].I = 0x04000000;
      bus.reg[1].I = 0x02000000;
      WRITE32LE(workRAM, 0);
      WRITE32LE(&workRAM[4], 0);
      SET_NZ(1);
      C_FLAG = false;
      SET_V(false);
      start(CODE, arm);
      idleLoops = skip != 0;
      idleReset();
      cpuTotalTicks = 0;
      cpuNextEvent = ticks;
      while (cpuTotalTicks < ticks)
      {
         const int before = cpuTotalTicks;
         if (skip && idleSkip())
            break;
         skipped |= cpuTotalTicks - before > 500;
         if (armState)
            armExecute();
         else
            thumbExecute();
      }
      for (i = 0; i < 16; i++)
         reg[skip][i] = bus.reg[i].I;
      time[skip] = cpuTotalTicks;
      flags[skip] = (N_FLAG ? 8 : 0) | (Z_FLAG ? 4 : 0) | (C_FLAG ? 2 : 0) | (V_FLAG ? 1 : 0);
      prefetch[skip] = bus.busPrefetchCount;
   }
   idleLoops = true;
   if (memcmp(reg[0], reg[1], sizeof(reg[0])) || time[0] != time[1] ||
         flags[0] != flags[1] || prefetch[0] != prefetch[1])
      return -1;
   return skipped;
}

/* The same over many events, some of which change what the loop at 0x03000000 loads,
 * its code or its registers. */
static bool same_over_events(bool from_rom)
{
   /* 1: ldrh r2, [r1];  cmp r2, r3;  add r4, r2, #1;  beq 1b;  mov r3, r2;  b 1b */
   static const uint32_t code[] = {
      0xE1D120B0, 0xE1520003, 0xE2824001, 0x0AFFFFFB, 0xE1A03002, 0xEAFFFFF9 };
   uint8_t *memory = from_rom ? rom + 0x200 : internalRAM;
   uint32_t seen[2][96][17];
   int i, k, skip;

   for (skip = 0; skip < 2; skip++)
   {
      idleReset();
      idleRunning = false;
      idleLoops = skip != 0;
      for (i = 0; i < 6; i++)
         WRITE32LE(&memory[i * 4], code[i]);
      for (i = 0; i < 128; i++)
         WRITE16LE(&workRAM[i * 2], i / 8);
      for (i = 0; i < 15; i++)
         bus.reg[i].I = 0;
      bus.reg[1].I = 0x02000000;
      SET_NZ(1);
      C_FLAG = false;
      SET_V(false);
      start(from_rom ? 0x08000200 : CODE, true);

      for (k = 0; k < 96; k++)
      {
         cpuTotalTicks = 0;
         cpuNextEvent = 300 + (k * 7) % 41;
         idleCheck = true;
         while (cpuTotalTicks < cpuNextEvent)
         {
            if (!(idleCheck && idleSkip()))
               armExecute();
            idleCheck = false;
         }
         for (i = 0; i < 16; i++)
            seen[skip][k][i] = bus.reg[i].I;
         seen[skip][k][16] = cpuTotalTicks;

         switch (k % 16)
         {
            case 3:              /* What it waits for */
               WRITE16LE(&workRAM[bus.reg[1].I & 0xFF], k);
               break;
            case 7:              /* An interrupt handler that is not as usual */
               bus.reg[1].I = 0x02000000 + k * 2;
               idleRunning = false;
               break;
            case 10:
               if (!from_rom)    /* add r4, r2, #k */
                  WRITE32LE(&memory[8], 0xE2824000 + k);
               break;
            case 13:
               bus.reg[4].I = k;
               idleRunning = false;
               break;
         }
      }
   }
   idleLoops = true;
   idleReset();
   return memcmp(seen[0], seen[1], sizeof(seen[0])) == 0;
}

static void test_waiting(void)
{
   /* 1: ldr r2, [r1];  cmp r2, #0;  beq 1b */
   static const uint32_t flag_thumb[] = { 0x2A00680A, 0x0000D0FC };
   static const uint32_t flag_arm[] = { 0xE5912000, 0xE3520000, 0x0AFFFFFC };
   /* 1: ldrh r2, [r0, #6];  cmp r2, #160;  bne 1b */
   static const uint32_t vcount[] = { 0xE1D020B6, 0xE35200A0, 0x1AFFFFFC };
   /* 1: mov r4, r3;  mov r3, r2;  ldrh r2, [r0, #4];  tst r4, #1;  beq 1b */
   static const uint32_t delayed[] = {
      0xE1A04003, 0xE1A03002, 0xE1D020B4, 0xE3140001, 0x0AFFFFFA };
   /* 1: add r3, r3, #1;  ldr r2, [r1];  cmp r2, #0;  beq 1b */
   static const uint32_t counts[] = {
      0xE2833001, 0xE5912000, 0xE3520000, 0x0AFFFFFB };
   /* The timer goes on every 1024 cycles.
    * 1: add r3, r0, #0x100;  ldrh r2, [r3];  cmp r2, #0;  bne 1b */
   static const uint32_t timer[] = {
      0xE2803C01, 0xE1D320B0, 0xE3520000, 0x1AFFFFFB };
   /* 1: str r5, [r1, #4];  ldr r2, [r1];  cmp r2, #0;  beq 1b */
   static const uint32_t stores[] = {
      0xE5815004, 0xE5912000, 0xE3520000, 0x0AFFFFFB };
   int i, ok;

   WRITE16LE(&ioMem[4], 4);
   for (i = 0, ok = 1; i < 40; i++)
      ok = ok && skips(flag_thumb, 2, false, 1000 + i) == 1 &&
         skips(flag_arm, 3, true, 1000 + i) == 1 &&
         skips(vcount, 3, true, 1000 + i) == 1 &&
         skips(delayed, 5, true, 1000 + i) == 1;
   result("loops that wait are skipped until the next event", ok);

   result("and the same over many events",
         same_over_events(false) && same_over_events(true));

   timer0On = true;
   timer0Ticks = 0x10000 << 10;
   timer0ClockReload = 10;
   for (i = 0, ok = 1; i < 40; i++)
      ok = ok && skips(counts, 4, true, 3000 + i) == 0 &&
         skips(timer, 4, true, 3000 + i) == 0 &&
         skips(stores, 4, true, 3000 + i) == 0;
   timer0On = false;
   result("loops with a count, a timer or a store are not", ok);
}

/* The table with the time of accesses to plain memory has to give the same as the
 * functions for any address, also for what is in the prefetch buffer then. */
static bool same_access_ticks(uint32_t code, bool arm, uint32_t address,
   uint32_t prefetched, int kind)
{
   static int (*const load[2][3])(uint32_t, uint32_t *) = {
      { thumbLoad32, thumbLoadU16, thumbLoadU8 },
      { armLoad32, armLoadU16, armLoadU8 } };
   static int (*const store[2][3])(uint32_t, uint32_t) = {
      { thumbStore32, thumbStore16, thumbStore8 },
      { armStore32, armStore16, armStore8 } };
   static const int size[3] = { 32, 16, 8 };
   const int bit32 = arm ? BITS_32 : BITS_16;
   uint32_t value[2], buffer[2];
   int ticks[2];

   start(code, arm);
   bus.busPrefetchCount = prefetched;
   ticks[0] = load[arm][kind](address, &value[0]);
   buffer[0] = bus.busPrefetchCount;
   bus.busPrefetchCount = prefetched;
   ticks[1] = memoryLoadSlow(address, &value[1], kind, bit32);
   buffer[1] = bus.busPrefetchCount;
   if (ticks[0] != ticks[1] || value[0] != value[1] || buffer[0] != buffer[1])
      return false;
   if ((address >> 24) >= 8 || (address >> 24) == 4)
      return true;

   bus.busPrefetchCount = prefetched;
   ticks[0] = store[arm][kind](address, 0x1234);
   buffer[0] = bus.busPrefetchCount;
   bus.busPrefetchCount = prefetched;
   ticks[1] = memoryStoreSlow(address, 0x1234, size[kind], bit32);
   buffer[1] = bus.busPrefetchCount;
   return ticks[0] == ticks[1] && buffer[0] == buffer[1];
}

static void test_access_ticks(void)
{
   static const uint32_t code[] = { 0x02000100, CODE, 0x08000200, 0x0A000200, 0x0C000200 };
   static const uint32_t address[] = { 0x02000800, 0x03000800, 0x04000004, 0x05000100,
      0x06000800, 0x07000100, 0x08001000, 0x09001000, 0x0A001000, 0x0C001000 };
   static const uint32_t prefetched[] = { 0, 1, 3, 7, 0x1F, 0xFF, 0x100, 0x1FF };
   int waitcnt, c, a, p, kind, arm;
   int bad = 0;

   for (waitcnt = 0; waitcnt < 0x8000; waitcnt += 0x25C)
   {
      CPUWriteHalfWord(0x04000204, waitcnt);
      for (c = 0; c < 5; c++)
         for (arm = 0; arm < 2; arm++)
            for (a = 0; a < 10; a++)
               for (p = 0; p < 8; p++)
                  for (kind = 0; kind < 3; kind++)
                     bad += !same_access_ticks(code[c], arm != 0, address[a],
                           prefetched[p], kind);
   }
   CPUWriteHalfWord(0x04000204, 0);
   bus.busPrefetchCount = 0;
   result("time of memory accesses", bad == 0);
}

/* All conditions with all flags: mov<cond> r0, #1 in ARM code, and b<cond> over the
 * next instruction in Thumb code */
static void test_conditions(void)
{
   int flags, cond;
   int bad = 0;

   for (flags = 0; flags < 16; flags++)
   {
      const bool n = (flags & 8) != 0, z = (flags & 4) != 0;
      const bool c = (flags & 2) != 0, v = (flags & 1) != 0;
      const bool expect[14] = { z, !z, c, !c, n, !n, v, !v, c && !z, !c || z,
         n == v, n != v, !z && n == v, z || n != v };

      for (cond = 0; cond < 14; cond++)
      {
         int thumb;
         for (thumb = 0; thumb < 2; thumb++)
         {
            WRITE32LE(internalRAM, thumb ? 0xD000 | (cond << 8) :
                  ((uint32_t)cond << 28) | 0x03A00001);
            SET_NZ(z ? 0 : 1);
            resultN = n ? 0x80000000 : 0;
            C_FLAG = c;
            SET_V(v);
            bus.reg[0].I = 0;
            start(CODE, !thumb);
            cpuTotalTicks = 0;
            cpuNextEvent = 1;
            if (thumb)
               thumbExecute();
            else
               armExecute();
            bad += expect[cond] != (thumb ? bus.armNextPC == CODE + 4 :
                  bus.reg[0].I == 1);
         }
      }
   }
   result("conditions", bad == 0);
}

int main(void)
{
   /* ldr r1,[pc,#12] / bx r1 / nop / nop / nop / address */
   static const uint32_t jump[] = {
      0xE59F100C, 0xE12FFF11, 0xE1A00000, 0xE1A00000, 0xE1A00000
   };
   /* add r0,#1 / nop / mov r2,pc / bx r2 in Thumb code, then in ARM code:
    * add r0,r0,#0x10 / sub r2,pc,#19 (back to the start) / bx r2 */
   static const uint16_t from_thumb[] = { 0x3001, 0x46C0, 0x467A, 0x4710 };
   static const uint32_t from_arm[] = { 0xE2800010, 0xE24F2013, 0xE12FFF12 };
   uint32_t i;
   int thumb, ok;

   if (!CPUSetupBuffers())
      return 1;
   CPUReset();

   result("adds", check_flags(0xE0900001, true, false, false));
   result("adcs", check_flags(0xE0B00001, true, false, true));
   result("subs", check_flags(0xE0500001, true, true, false));
   result("sbcs", check_flags(0xE0D00001, true, true, true));
   result("adds, Thumb", check_flags(0x1840, false, false, false));
   result("adcs, Thumb", check_flags(0x4148, false, false, true));
   result("subs, Thumb", check_flags(0x1A40, false, true, false));
   result("sbcs, Thumb", check_flags(0x4188, false, true, true));

   /* movs r0,r0,ror r1 and ror r0,r1: only the low 5 bits rotate */
   ok = 1;
   for (thumb = 0; thumb < 2; thumb++)
      for (i = 1; i < 256; i++)
      {
         const uint32_t bits = i & 31;
         const uint32_t res = bits ?
            (0x80000F01 >> bits) | (0x80000F01u << (32 - bits)) : 0x80000F01;
         if (thumb)
            WRITE16LE(internalRAM, 0x41C8);
         else
            WRITE32LE(internalRAM, 0xE1B00170);
         bus.reg[0].I = 0x80000F01;
         bus.reg[1].I = i;
         start(CODE, !thumb);
         run(1);
         ok = ok && bus.reg[0].I == res && (C_FLAG != 0) == (res >> 31);
      }
   result("rotations by a register", ok);

   for (i = 0; i < 4; i++)
      WRITE16LE(&internalRAM[i * 2], from_thumb[i]);
   for (i = 0; i < 3; i++)
      WRITE32LE(&internalRAM[8 + i * 4], from_arm[i]);
   bus.reg[0].I = 0;
   start(CODE, false);
   for (i = 0; i < 70; i++)    /* 10 times */
      run(1);
   result("changes between ARM and Thumb", bus.reg[0].I == 0xAA);
   run(5000);
   result("the same, without stops", bus.reg[0].I > 0xAA && bus.armNextPC < CODE + 20);

   /* ROM has 32 MB, seen three times: mov r0,#42 and a branch to itself, for both
    * kinds of code and in both halves */
   for (i = 0; i < 0x2000000; i += 0x1000000)
   {
      WRITE32LE(&rom[i], 0xE3A0002A);
      WRITE32LE(&rom[i + 4], 0xEAFFFFFE);
      WRITE16LE(&rom[i + 0x100], 0x202A);
      WRITE16LE(&rom[i + 0x102], 0xE7FE);
   }
   for (i = 0; i < 5; i++)
      WRITE32LE(&internalRAM[i * 4], jump[i]);
   ok = 1;
   for (i = 0x08; i <= 0x0D; i++)
      for (thumb = 0; thumb < 2; thumb++)
      {
         WRITE32LE(&internalRAM[20], (i << 24) | (thumb ? 0x101 : 0));
         bus.reg[0].I = 0;
         start(CODE, true);
         run(200);
         ok = ok && bus.reg[0].I == 42 && bus.armNextPC >> 24 == i;
      }
   result("programs at all addresses of ROM", ok);

   /* Where there is no memory it only has to go on */
   for (i = 0; i < 256; i++)
      for (thumb = 0; thumb < 2; thumb++)
      {
         if (i == 0 || (i >= 2 && i <= 14))
            continue;
         WRITE32LE(&internalRAM[20], (i << 24) | thumb);
         start(CODE, true);
         run(200);
      }
   result("jumps to where there is no memory", 1);

   /* External RAM is 16 bits wide, with 2 wait states for each access */
   result("time of LDRH and LDRB",
         thumb_ticks(CODE, 0x5A88, 0x02000000) == 5 &&
         thumb_ticks(CODE, 0x5C88, 0x02000000) == 5 &&
         thumb_ticks(CODE, 0x5888, 0x02000000) == 8);
   result("time of SWP and SWPB",
         arm_ticks(0xE1010090) == 14 && arm_ticks(0xE1410090) == 8);

   /* From ROM with prefetch: 2 wait states are 2 halfwords, and the
    * instruction takes the first one. Without any they are 1. */
   CPUWriteHalfWord(0x04000204, 0x4014);
   ok = thumb_ticks(0x08000200, 0x5C88, 0x02000000) == 3 + 2 + 0;
   ok = ok && bus.busPrefetchCount == 0;
   ok = ok && thumb_ticks(0x08000200, 0x5C88, 0x03000000) == 3 + 0 + 0;
   ok = ok && bus.busPrefetchCount == 0;
   result("prefetch while data is loaded", ok);
   CPUWriteHalfWord(0x04000204, 0);

   /* Loads from SP are like all others */
   WRITE32LE(&internalRAM[0x100], 0x44332211);
   thumb_ticks(CODE, 0x9800, 0x03000101);
   result("unaligned load from SP", bus.reg[0].I == 0x11443322);

   test_waiting();
   test_access_ticks();
   test_conditions();

   CPUCleanUp();
   if (failed)
      printf("%d FAILED\n", failed);
   else
      printf("PASSED\n");
   return failed != 0;
}
