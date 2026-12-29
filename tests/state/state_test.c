/* Save states: that a program goes on exactly as it did, with the same sound, and
 * that damaged ones do no harm. Also other things that a program or a file must not
 * be able to do, which end up in the same places. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libretro.h"

#define IMAGE_SIZE   0x10000
#define FRAMES       12
#define DAMAGED      400      /* States with random changes */
#define MAX_SAMPLES  (64 * 1024)

/* Plays noise from the ROM with a FIFO, timer 0 and DMA 1, and a square wave, and
 * counts in EWRAM. The last word sets the timer. */
static const unsigned long sound_code[] = {
   0xe3a00301UL, 0xe3a01080UL, 0xe1c018b4UL, 0xe3a01c0bUL,
   0xe381100fUL, 0xe1c018b2UL, 0xe3a01077UL, 0xe3811cffUL,
   0xe1c018b0UL, 0xe3a01a0fUL, 0xe38110b0UL, 0xe1c016b2UL,
   0xe3a01c85UL, 0xe1c016b4UL, 0xe3a02302UL, 0xe2822b01UL,
   0xe58020bcUL, 0xe28030a0UL, 0xe58030c0UL, 0xe3a014b6UL,
   0xe3811501UL, 0xe3811004UL, 0xe58010c4UL, 0xe59f1010UL,
   0xe5801100UL, 0xe3a05402UL, 0xe2844001UL, 0xe5854000UL,
   0xeafffffcUL, 0x0080fb00UL
};
#define TIMER_WORD (sizeof(sound_code) / sizeof(sound_code[0]) - 1)

/* Writes to the last block of an EEPROM, with all of the address bits that do not
 * matter set too: 0xBF and 7 times 0xFF. Then it sends much longer transfers than
 * there are. */
static const unsigned long eeprom_code[] = {
   0xe3a00301UL, 0xe3a05402UL, 0xe3e01000UL, 0xe3a02b01UL,
   0xe4851004UL, 0xe2522001UL, 0x1afffffcUL, 0xe3a05402UL,
   0xe3a0640dUL, 0xe3a01000UL, 0xe1c510b2UL, 0xe1c512b2UL,
   0xe3a04051UL, 0xeb000007UL, 0xe3a04b02UL, 0xeb000005UL,
   0xe3a04b02UL, 0xeb000003UL, 0xe3a01001UL, 0xe2855a01UL,
   0xe5851000UL, 0xeafffffeUL, 0xe58050d4UL, 0xe58060d8UL,
   0xe3847102UL, 0xe58070dcUL, 0xe12fff1eUL
};

/* Turns the forced blank on and off 0x200000 times. */
static const unsigned long blank_code[] = {
   0xe3a00301UL, 0xe3a02602UL, 0xe3a01080UL, 0xe1c010b0UL,
   0xe3a01000UL, 0xe1c010b0UL, 0xe2522001UL, 0x1afffff9UL,
   0xeafffffeUL
};

/* A DMA from ROM to EWRAM that takes more than three frames, again and again. */
static const unsigned long dma_code[] = {
   0xe3a00301UL, 0xe3a01302UL, 0xe58010d4UL, 0xe3a01402UL,
   0xe58010d8UL, 0xe3a01321UL, 0xe58010dcUL, 0xeafffff8UL
};

/* Calls ArcTan, ArcTan2, MidiKey2Freq (the last time with a key that is far too low,
 * so that the result is 0)
 * and BgAffineSet with values that overflow, puts the last result in EWRAM, and reads with ldrh r5, [pc, r1]!, which leaves the PC where nothing is. */
static const unsigned long bus_code[] = {
   0xe3a00102UL, 0xe3e01000UL, 0xef090000UL, 0xe3a00102UL,
   0xe3e01000UL, 0xef0a0000UL, 0xe3a00302UL, 0xe2800b01UL,
   0xe3a01402UL, 0xe3a02b02UL, 0xef0e0000UL, 0xe3a00302UL,
   0xe3a01000UL, 0xe3a0247fUL, 0xef1f0000UL, 0xe3a00302UL,
   0xe3a01102UL, 0xe3a02000UL, 0xef1f0000UL, 0xe3a00302UL,
   0xe2800b01UL, 0xe3e01b3fUL, 0xe3a02000UL, 0xef1f0000UL,
   0xe3a04402UL, 0xe5840000UL, 0xe3a01102UL, 0xe1bf50b1UL,
   0xeafffffeUL
};

/* Unpacks with a Huffman tree of zeros, which has no end, over a word that is not 0 */
static const unsigned long tree_code[] = {
   0xe3a00402UL, 0xe3a01f4aUL, 0xe5801000UL, 0xe2801b02UL,
   0xe5811000UL, 0xef130000UL, 0xeafffffeUL
};

static unsigned char image[IMAGE_SIZE];
static unsigned char *state, *state2, *changed;
static short samples[2][MAX_SAMPLES];
static size_t sample_count[2];
static int recording = -1;
static unsigned long picture;
static unsigned long pictures;
static unsigned long heard;     /* Pairs of samples */
static unsigned long seed = 1;

static unsigned long rnd(unsigned long n)
{
   seed ^= (seed << 13) & 0xFFFFFFFFUL;
   seed ^= seed >> 17;
   seed ^= (seed << 5) & 0xFFFFFFFFUL;
   return (seed >> 4) % n;
}

static void put_word(unsigned char *p, unsigned long w)
{
   p[0] = (unsigned char)(w & 0xff);
   p[1] = (unsigned char)((w >> 8) & 0xff);
   p[2] = (unsigned char)((w >> 16) & 0xff);
   p[3] = (unsigned char)((w >> 24) & 0xff);
}

static void video_cb(const void *data, unsigned width, unsigned height,
      size_t pitch)
{
   unsigned x, y;
   if (!data)
      return;
   pictures++;
   for (y = 0; y < height; y++)
      for (x = 0; x < width * 2; x++)
         picture = (picture * 33 +
               ((const unsigned char*)data)[y * pitch + x]) & 0xFFFFFFFFUL;
}

static bool environ_cb(unsigned cmd, void *data)
{
   (void)data;
   return cmd == RETRO_ENVIRONMENT_SET_PIXEL_FORMAT;
}

static size_t audio_batch_cb(const int16_t *data, size_t frames)
{
   size_t i;
   heard += (unsigned long)frames;
   if (recording >= 0)
      for (i = 0; i < frames * 2; i++)
         if (sample_count[recording] < MAX_SAMPLES)
            samples[recording][sample_count[recording]++] = data[i];
   return frames;
}

static void audio_cb(int16_t left, int16_t right)
{
   int16_t frame[2];
   frame[0] = left;
   frame[1] = right;
   audio_batch_cb(frame, 1);
}

static void input_poll_cb(void) { }

static int16_t input_state_cb(unsigned port, unsigned device,
      unsigned index, unsigned id)
{
   (void)port;
   (void)device;
   (void)index;
   (void)id;
   return 0;
}

static void run(int frames)
{
   while (frames--)
      retro_run();
}

static int load(const void *data, size_t size)
{
   struct retro_game_info info;
   memset(&info, 0, sizeof(info));
   info.data = data;
   info.size = size;
   return retro_load_game(&info);
}

static int load_code(const unsigned long *code, size_t words)
{
   size_t i;
   memset(image, 0, sizeof(image));
   put_word(image, 0xea00002eUL); /* b 0x080000c0 */
   image[0xb2] = 0x96;
   for (i = 0; i < words; i++)
      put_word(image + 0xc0 + i * 4, code[i]);
   for (i = 0x400; i < sizeof(image); i++)
      image[i] = (unsigned char)rnd(256);
   return load(image, sizeof(image));
}

static int same_sound(void)
{
   return sample_count[0] && sample_count[0] == sample_count[1] &&
      !memcmp(samples[0], samples[1], sample_count[0] * sizeof(short));
}

static int result(int ok, const char *name)
{
   printf("%s %s\n", ok ? "ok  " : "FAIL", name);
   return ok ? 0 : 1;
}

static int check_repeat(size_t size)
{
   unsigned long pictures[2];
   int i, failed = 0;

   sample_count[0] = sample_count[1] = 0;
   if (!retro_serialize(state, size))
      return result(0, "save");
   for (i = 0; i < 2; i++)
   {
      picture   = 0;
      recording = i;
      run(FRAMES);
      recording = -1;
      pictures[i] = picture;
      if (!retro_serialize(i ? changed : state2, size) ||
            !retro_unserialize(state, size))
         return result(0, "save and load");
   }
   failed += result(!memcmp(state2, changed, size) &&
         pictures[0] == pictures[1], "a loaded state goes on as it did");
   failed += result(same_sound(), "with the same sound");

   /* What frontends do to hide the latency of a program */
   sample_count[1] = 0;
   for (i = 0; i < FRAMES; i++)
   {
      recording = 1;
      run(1);
      recording = -1;
      retro_serialize(state2, size);
      run(1);
      retro_unserialize(state2, size);
   }
   failed += result(same_sound(), "the same sound if each frame loads a state");
   return failed;
}

static int check_sizes(size_t size, size_t old_size)
{
   int failed = 0;
   size_t i;

   memset(changed, 0x55, size);
   failed += result(!retro_serialize(changed, size - 1), "a buffer that is too short");
   for (i = 0; i < size && changed[i] == 0x55; i++);
   failed += result(i == size, "nothing written to it");

   retro_serialize(state, size);
   run(1);
   retro_serialize(state2, size);
   failed += result(!retro_unserialize(state, old_size - 1) &&
         !retro_unserialize(state, 2), "a state that is cut off");
   retro_serialize(changed, size);
   failed += result(!memcmp(changed, state2, size), "nothing loaded from it");
   failed += result(retro_unserialize(state, old_size), "a state without the mixer");
   return failed;
}

/* Changes some words, mostly out of the big blocks of memory, and runs it */
static void run_damaged(size_t size)
{
   static const unsigned long values[] = { 0xFFFFFFFFUL, 0x7FFFFFFFUL,
      0x80000000UL, 0, 1, 0x20, 0xFFFF, 0x10000 };
   unsigned long count = 1 + rnd(12);

   memcpy(changed, state, size);
   while (count--)
   {
      unsigned long at = rnd(8) ? rnd(700) : rnd((unsigned long)size / 4) * 4;
      if (!rnd(3))
         at = (unsigned long)size - 7200 + rnd(550);
      if (!rnd(4))
         at = 0x48000 + 0x20000 + 0xC00 + 200 + rnd(1000);
      if (at < 24)
         at += 24;     /* The version and the name have to be the same */
      if (at > size - 4)
         at = (unsigned long)size - 4;
      put_word(changed + at, rnd(3) ? values[rnd(8)] : rnd(0x10000000));
   }
   retro_unserialize(changed, size);
   run(2);
   retro_serialize(state2, size);
}

static int check_eeprom(void)
{
   const unsigned char *save;
   int i;

   if (!load_code(eeprom_code, sizeof(eeprom_code) / sizeof(eeprom_code[0])))
      return result(0, "load the EEPROM program");
   run(3);
   /* 128 KB of flash, and then the EEPROM */
   save = (const unsigned char*)retro_get_memory_data(RETRO_MEMORY_SAVE_RAM);
   if (retro_get_memory_size(RETRO_MEMORY_SAVE_RAM) > 0x20000)
      save += 0x20000;
   for (i = 1; i < 8 && save[0x1FF8 + i] == 0xFF; i++);
   return result(save[0x1FF8] == 0xBF && i == 8, "the last block of the EEPROM");
}

/* That each call of retro_run gives one picture, and the sound of one frame */
static int check_frames(const unsigned long *code, size_t words, const char *name)
{
   int ok, i;

   if (!load_code(code, words))
      return result(0, name);
   for (i = 0, ok = 1; i < FRAMES; i++)
   {
      pictures = 0;
      heard    = 0;
      run(1);
      /* The first one starts in the middle of a frame */
      if (pictures != 1 || (heard < 535 && i) || heard > 536)
         ok = 0;
   }
   return result(ok, name);
}

/* That the sound of a frame comes with its picture, and not with the next one */
static int check_sound_time(void)
{
   if (!load_code(sound_code, TIMER_WORD + 1))
      return result(0, "load the sound program");
   heard = 0;
   run(1);
   return result(heard > 0, "sound in the first frame");
}

static int check_bus(void)
{
   const unsigned char *ram;

   if (!load_code(bus_code, sizeof(bus_code) / sizeof(bus_code[0])))
      return result(0, "load the program for the BIOS calls");
   run(2);
   ram = (const unsigned char*)retro_get_memory_data(RETRO_MEMORY_SYSTEM_RAM);
   return result(!(ram[0] | ram[1] | ram[2] | ram[3]),
         "BIOS calls and a read from where nothing is");
}

static int check_tree(void)
{
   const unsigned char *ram;

   if (!load_code(tree_code, sizeof(tree_code) / sizeof(tree_code[0])))
      return result(0, "load the program with the tree");
   run(1);
   ram = (const unsigned char*)retro_get_memory_data(RETRO_MEMORY_SYSTEM_RAM);
   return result(ram[0x800] || ram[0x801] || ram[0x802] || ram[0x803],
         "a Huffman tree without an end");
}

int main(void)
{
   unsigned long fast[sizeof(sound_code) / sizeof(sound_code[0])];
   unsigned char *large;
   size_t size, old_size;
   int failed = 0, i;

   retro_set_environment(environ_cb);
   retro_set_video_refresh(video_cb);
   retro_set_audio_sample(audio_cb);
   retro_set_audio_sample_batch(audio_batch_cb);
   retro_set_input_poll(input_poll_cb);
   retro_set_input_state(input_state_cb);
   retro_init();

   if (!load_code(sound_code, TIMER_WORD + 1))
   {
      printf("FAIL load\n");
      return 1;
   }
   size     = retro_serialize_size();
   old_size = 569336;   /* Of version 11 before it had the mixer */
   state    = (unsigned char*)malloc(size);
   state2   = (unsigned char*)malloc(size);
   changed  = (unsigned char*)malloc(size);
   if (!state || !state2 || !changed)
      return 1;
   memset(state2, 0, size);
   memset(changed, 0, size);

   run(5);
   failed += check_repeat(size);
   failed += check_sizes(size, old_size);
   retro_serialize(state, size);
   for (i = 0; i < DAMAGED; i++)
      run_damaged(size);
   failed += result(1, "damaged states");

   failed += check_eeprom();
   failed += check_bus();
   failed += check_tree();
   failed += check_sound_time();
   failed += check_frames(sound_code, TIMER_WORD + 1, "one picture and its sound");
   failed += check_frames(dma_code, sizeof(dma_code) / sizeof(dma_code[0]),
         "a DMA of more than three frames");
   failed += check_frames(blank_code, sizeof(blank_code) / sizeof(blank_code[0]),
         "a forced blank that goes on and off");

   /* A timer that overflows in each cycle: the DMA for its samples takes longer */
   memcpy(fast, sound_code, sizeof(fast));
   fast[TIMER_WORD] = 0x0080FFFFUL;
   load_code(fast, TIMER_WORD + 1);
   run(3);
   failed += result(1, "a FIFO that is too fast");

   /* More than a cartridge has */
   large = (unsigned char*)calloc(1, 0x2000000 + 0x10001);
   if (large)
   {
      memcpy(large, image, sizeof(image));
      failed += result(load(large, 0x2000000 + 0x10001), "a file that is too large");
      run(1);
      failed += result(load(large, 0x10001), "a file with an odd size");
      run(1);
      free(large);
   }
   retro_deinit();

   free(state);
   free(state2);
   free(changed);
   printf("%s\n", failed ? "FAILED" : "PASSED");
   return failed != 0;
}
