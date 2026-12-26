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

   CPUCleanUp();
   if (failed)
      printf("%d FAILED\n", failed);
   else
      printf("PASSED\n");
   return failed != 0;
}
