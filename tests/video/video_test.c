/* Test of the renderer in gba.c on its own: random scenes with backgrounds of all
 * modes, objects, windows and effects are compared with a model that works out
 * each pixel by itself, from the rules of the hardware.
 *
 *   make check
 *   make THREADED=1 check
 *   make SANITIZER=address,undefined check */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../../src/gba.c"

#define SCENES 400      /* Of each kind */

typedef uint8_t  u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef int16_t  s16;
typedef int32_t  s32;

/* What gba.c takes from the frontend */
uint8_t libretro_save_buf[0x20000 + 0x2000];
void systemDrawScreen(void) { }
void systemMessage(const char *fmt, ...) { (void)fmt; }
void systemOnWriteDataToSoundBuffer(int16_t *data, int length)
{
   (void)data;
   (void)length;
}

/* Registers are kept as the program writes them, for the model */
static u16 regs[0x200];
static u16 pal[512];
static u16 attrs[512];
static u32 seed = 1;

#define read_ioreg(r)     regs[(r) >> 1]
#define read_ioreg32(r)   (regs[(r) >> 1] | ((u32)regs[((r) >> 1) + 1] << 16))
#define write_ioreg(r, v) (regs[(r) >> 1] = (u16)(v))

#define IO_DISPCNT   0x00
#define IO_BGCNT(n)  (0x08 + (n) * 2)
#define IO_BGHOFS(n) (0x10 + (n) * 4)
#define IO_BGVOFS(n) (0x12 + (n) * 4)
#define IO_BGPA(n)   (0x20 + ((n) - 2) * 16)
#define IO_BGX(n)    (0x28 + ((n) - 2) * 16)
#define IO_WIN0H     0x40
#define IO_WIN0V     0x44
#define IO_WININ     0x48
#define IO_WINOUT    0x4A
#define IO_MOSAIC    0x4C
#define IO_BLDCNT    0x50
#define IO_BLDALPHA  0x52
#define IO_BLDY      0x54

static u32 rnd(u32 n)
{
   seed ^= seed << 13;
   seed ^= seed >> 17;
   seed ^= seed << 5;
   return (seed >> 4) % n;
}

static u32 vram16(u32 at)
{
   return vram[at] | (vram[at + 1] << 8);
}

/* A pixel of the 8x8 tile at an offset in a part of VRAM, which wraps around */
static u32 tile_color(const u8 *part, u32 mask, u32 at,
      u32 x, u32 y, int is8bpp)
{
   if (is8bpp)
      return part[(at + y * 8 + x) & mask];
   return (part[(at + y * 4 + x / 2) & mask] >> ((x & 1) * 4)) & 0xF;
}

/* The palette index of a text background, 0 if transparent */
static u32 bg_pixel(u32 bg, u32 x, u32 y)
{
   u32 cnt    = read_ioreg(IO_BGCNT(bg));
   u32 mosaic = (cnt & 0x40) ? read_ioreg(IO_MOSAIC) : 0;
   u32 base   = ((cnt >> 2) & 3) * 0x4000;
   u32 map    = ((cnt >> 8) & 0x1F) * 0x800;
   int is8bpp = (cnt & 0x80) != 0;
   u32 tile, at, color;

   x -= x % ((mosaic & 0xF) + 1);
   y -= y % (((mosaic >> 4) & 0xF) + 1);
   x += read_ioreg(IO_BGHOFS(bg));
   y += read_ioreg(IO_BGVOFS(bg));

   /* Blocks of 32x32 tiles, one or two in each direction */
   if ((x & 256) && (cnt & 0x4000))
      map += 0x800;
   if ((y & 256) && (cnt & 0x8000))
      map += (cnt & 0x4000) ? 0x1000 : 0x800;
   x &= 255;
   y &= 255;
   tile = vram16(map + (y / 8) * 64 + (x / 8) * 2);

   /* Backgrounds have no tiles past 64KB */
   at = base + (tile & 0x3FF) * (is8bpp ? 64 : 32);
   if (at >= 0x10000)
      return 0;
   color = tile_color(vram, 0xFFFF, at, (tile & 0x400) ? 7 - x % 8 : x % 8,
         (tile & 0x800) ? 7 - y % 8 : y % 8, is8bpp);
   return (color && !is8bpp) ? color + (tile >> 12) * 16 : color;
}

/* The position in an affine background or bitmap that a pixel shows */
static void affine_pixel(u32 bg, u32 x, u32 y, s32 *px, s32 *py)
{
   u32 cnt    = read_ioreg(IO_BGCNT(bg));
   u32 mosaic = (cnt & 0x40) ? read_ioreg(IO_MOSAIC) : 0;
   s32 refx   = (s32)(read_ioreg32(IO_BGX(bg)) << 4) >> 4;
   s32 refy   = (s32)(read_ioreg32(IO_BGX(bg) + 4) << 4) >> 4;

   x -= x % ((mosaic & 0xF) + 1);
   y -= y % (((mosaic >> 4) & 0xF) + 1);
   *px = (refx + (s16)read_ioreg(IO_BGPA(bg)) * (s32)x +
                 (s16)read_ioreg(IO_BGPA(bg) + 2) * (s32)y) >> 8;
   *py = (refy + (s16)read_ioreg(IO_BGPA(bg) + 4) * (s32)x +
                 (s16)read_ioreg(IO_BGPA(bg) + 6) * (s32)y) >> 8;
}

/* The palette index of an affine background, 0 if transparent */
static u32 affine_bg_pixel(u32 bg, u32 x, u32 y)
{
   u32 cnt  = read_ioreg(IO_BGCNT(bg));
   s32 size = 128 << (cnt >> 14);
   u32 tile;
   s32 px, py;

   affine_pixel(bg, x, y, &px, &py);
   if (cnt & 0x2000)
   {
      px &= size - 1;
      py &= size - 1;
   }
   if (px < 0 || py < 0 || px >= size || py >= size)
      return 0;
   tile = vram[((cnt >> 8) & 0x1F) * 0x800 + (py / 8) * (size / 8) + px / 8];
   return vram[((cnt >> 2) & 3) * 0x4000 + tile * 64 + (py % 8) * 8 + px % 8];
}

/* The color of a bitmap, -1 if transparent */
static s32 bitmap_pixel(u32 mode, u32 x, u32 y)
{
   s32 w = (mode == 5) ? 160 : 240, h = (mode == 5) ? 128 : 160;
   u32 base = (mode != 3 && (read_ioreg(IO_DISPCNT) & 0x10)) ? 0xA000 : 0;
   s32 px, py;
   u32 val;

   affine_pixel(2, x, y, &px, &py);
   if (px < 0 || py < 0 || px >= w || py >= h)
      return -1;
   if (mode == 4)
   {
      val = vram[base + py * w + px];
      return val ? pal[val] : -1;
   }
   val = vram16(base + (py * w + px) * 2);
   return val;
}

/* The color of a background, -1 if transparent */
static s32 layer_color(u32 bg, u32 x, u32 y)
{
   u32 mode = read_ioreg(IO_DISPCNT) & 7;
   u32 color;
   if (mode >= 3)
      return bitmap_pixel(mode, x, y);
   color = (mode && bg >= 2) ? affine_bg_pixel(bg, x, y) : bg_pixel(bg, x, y);
   return color ? pal[color] : -1;
}

/* What an object has at a pixel: -1 if it does not get there, 0 if it is
 * transparent there */
static int obj_pixel(const u16 *attr, s32 x, s32 y)
{
   static const u8 sizes[3][4][2] = {
      { { 8, 8 }, { 16, 16 }, { 32, 32 }, { 64, 64 } },
      { { 16, 8 }, { 32, 8 }, { 32, 16 }, { 64, 32 } },
      { { 8, 16 }, { 8, 32 }, { 16, 32 }, { 32, 64 } }
   };
   u32 a0 = (attr[0]), a1 = (attr[1]), a2 = (attr[2]);
   s32 w  = sizes[a0 >> 14][a1 >> 14][0];
   s32 h  = sizes[a0 >> 14][a1 >> 14][1];
   s32 left   = (a1 & 0x1FF) - ((a1 & 0x100) << 1);
   s32 top    = a0 & 0xFF;
   int is8bpp = (a0 & 0x2000) != 0;
   u32 at, color;

   /* It goes around if it is past the end of the 256 lines */
   if (top + h * ((a0 & 0x300) == 0x300 ? 2 : 1) > 256)
      top -= 256;

   /* Vertical mosaic shows the first line of the step, or of the object */
   if ((a0 & 0x1000) && ((a0 >> 10) & 3) != 2 && y >= top)
   {
      s32 bottom = top + h * ((a0 & 0x300) == 0x300 ? 2 : 1);
      if (y >= bottom)
         return -1;
      y -= y % ((read_ioreg(IO_MOSAIC) >> 12) + 1);
      if (y < top)
         y = top;
   }

   x -= left;
   y -= top;
   if (a0 & 0x100)
   {
      /* The matrix applies from the center. Outside of the object's own size
       * there is nothing. */
      const u16 *m = &attrs[((a1 >> 9) & 0x1F) * 16];
      s32 dbl = (a0 & 0x200) ? 2 : 1;
      s32 tx, ty;
      if (x < 0 || y < 0 || x >= w * dbl || y >= h * dbl)
         return -1;
      x -= w * dbl / 2;
      y -= h * dbl / 2;
      tx = (s16)(m[3])  * x + (s16)(m[7])  * y + w * 128;
      ty = (s16)(m[11]) * x + (s16)(m[15]) * y + h * 128;
      if (tx < 0 || ty < 0 || tx >= w * 256 || ty >= h * 256)
         return -1;
      x = tx >> 8;
      y = ty >> 8;
   }
   else
   {
      if (x < 0 || y < 0 || x >= w || y >= h)
         return -1;
      if (a1 & 0x1000)
         x = w - 1 - x;
      if (a1 & 0x2000)
         y = h - 1 - y;
   }

   if (read_ioreg(IO_DISPCNT) & 0x40)
      at = (a2 & 0x3FF) * 32 +
         ((y / 8) * (w / 8) + x / 8) * (is8bpp ? 64 : 32);
   else     /* Rows of 32 tiles, or of 16 with 256 colors from an even one on */
      at = (a2 & (is8bpp ? 0x3FE : 0x3FF)) * 32 + (y / 8) * 1024 +
         (x / 8) * (is8bpp ? 64 : 32);
   color = tile_color(&vram[0x10000], 0x7FFF, at, x % 8, y % 8, is8bpp);
   if (!color)
      return 0;
   return 256 + color + (is8bpp ? 0 : (a2 >> 12) * 16);
}

/* The object that is seen in a pixel, by its color or 0, and what is there of
 * the last one that counted: its priority and whether it has mosaic. */
struct obj_seen
{
   u32 color, prio, mosaic, blend;
};

static struct obj_seen seen_obj(u32 x, u32 y)
{
   struct obj_seen seen = { 0, 0, 0, 0 };
   u32 bitmap = (read_ioreg(IO_DISPCNT) & 7) >= 3;
   u32 i;

   /* The first object with the best priority is seen. If it is a transparent
    * pixel what has the best priority, then it is seen with that priority the
    * object that was. */
   for (i = 0; i < 128; i++)
   {
      const u16 *attr = &attrs[i * 4];
      u32 a0 = (attr[0]), a2 = (attr[2]);
      u32 prio = (a2 >> 10) & 3, window = ((a0 >> 10) & 3) == 2;
      int color;
      if ((a0 & 0x300) == 0x200 || (bitmap && !(a2 & 0x200)))
         continue;
      color = obj_pixel(attr, x, y);
      if (color < 0 || (color > 0 && window) ||
            (seen.color && prio >= seen.prio))
         continue;
      if (color > 0)
      {
         seen.color = color;
         seen.blend = ((a0 >> 10) & 3) == 1;
      }
      seen.prio   = prio;
      seen.mosaic = !window && (a0 & 0x1000);
   }
   return seen;
}

/* Changes each channel of a color, from what it is in another one */
static u32 mix(u32 c1, u32 c2, u32 a, u32 b, u32 effect)
{
   u32 i, out = 0;
   for (i = 0; i < 3; i++)
   {
      u32 max = 31;
      u32 v   = (c1 >> (i * 5)) & 31;
      if (effect == 2)
         v += ((max - v) * b + 8) / 16;
      else if (effect == 3)
         v -= (v * b + 7) / 16;
      else
         v = (v * a + ((c2 >> (i * 5)) & 31) * b + 8) / 16;
      out |= (v > max ? max : v) << (i * 5);
   }
   return out;
}

static u32 factor(u32 value)
{
   value &= 0x1F;
   return value > 16 ? 16 : value;
}

/* Whether a pixel is in an object of the window */
static int in_obj_window(u32 x, u32 y)
{
   u32 bitmap = (read_ioreg(IO_DISPCNT) & 7) >= 3;
   u32 i;
   for (i = 0; i < 128; i++)
   {
      const u16 *attr = &attrs[i * 4];
      if ((attr[0] & 0xC00) == 0x800 && (attr[0] & 0x300) != 0x200 &&
            !(bitmap && !(attr[2] & 0x200)) && obj_pixel(attr, x, y) > 0)
         return 1;
   }
   return 0;
}

/* Whether a position is in one direction of a window, which can go around */
static int in_window(u32 at, u32 range)
{
   u32 start = range >> 8, end = range & 0xFF;
   return (start <= end) ? at >= start && at < end : at >= start || at < end;
}

/* The bits of WININ or WINOUT for a pixel: the layers, and bit 5 for effects */
static u32 window_flags(u32 x, u32 y)
{
   u32 enabled = read_ioreg(IO_DISPCNT) >> 13;
   if (!enabled)
      return 0x3F;
   if ((enabled & 1) && in_window(x, read_ioreg(IO_WIN0H)) &&
         in_window(y, read_ioreg(IO_WIN0V)))
      return read_ioreg(IO_WININ) & 0x3F;
   if ((enabled & 2) && in_window(x, read_ioreg(IO_WIN0H + 2)) &&
         in_window(y, read_ioreg(IO_WIN0V + 2)))
      return (read_ioreg(IO_WININ) >> 8) & 0x3F;
   if ((enabled & 4) && in_obj_window(x, y))
      return (read_ioreg(IO_WINOUT) >> 8) & 0x3F;
   return read_ioreg(IO_WINOUT) & 0x3F;
}

/* The colors of a line, with all layers */
static void model_line(u32 y, u16 *line)
{
   static const u8 layers[] = { 0xF, 0x7, 0xC, 0x4, 0x4, 0x4 };
   u32 dispcnt = read_ioreg(IO_DISPCNT);
   u32 bgs     = (dispcnt >> 8) & layers[dispcnt & 7];
   u32 mosh    = ((read_ioreg(IO_MOSAIC) >> 8) & 0xF) + 1;
   struct obj_seen held = { 0, 0, 0, 0 };
   u32 x, prio, i;

   for (x = 0; x < 240; x++)
   {
      struct obj_seen obj = seen_obj(x, y);
      u32 bldcnt = read_ioreg(IO_BLDCNT), effect = (bldcnt >> 6) & 3;
      u32 flags  = window_flags(x, y);
      u32 color[2], target[2], count = 0;      /* The two that are on top */

      /* Mosaic applies to the line of objects, not to each of them */
      if (x % mosh == 0 || !obj.mosaic || !held.mosaic || obj.prio < held.prio)
         held = obj;

      for (prio = 0; prio < 4; prio++)
      {
         if (held.color && held.prio == prio && (flags & 0x10) && count < 2)
         {
            color[count] = pal[held.color];
            target[count++] = 4;
         }
         for (i = 0; i < 4 && count < 2; i++)
            if ((bgs & flags & (1 << i)) &&
                  (read_ioreg(IO_BGCNT(i)) & 3) == prio)
            {
               s32 bg = layer_color(i, x, y);
               if (bg >= 0)
               {
                  color[count] = bg;
                  target[count++] = i;
               }
            }
      }
      if (count < 2)
      {
         color[count] = pal[0];
         target[count++] = 5;
      }

      /* An object that is semi-transparent blends whatever the effect is */
      if (count == 2 && (bldcnt & (0x100 << target[1])) &&
            ((target[0] == 4 && held.blend) ||
             (effect == 1 && (flags & 0x20) && (bldcnt & (1 << target[0])))))
         color[0] = mix(color[0], color[1], factor(read_ioreg(IO_BLDALPHA)),
               factor(read_ioreg(IO_BLDALPHA) >> 8), 1);
      else if (effect >= 2 && (flags & 0x20) && (bldcnt & (1 << target[0])))
         color[0] = mix(color[0], 0, 0, factor(read_ioreg(IO_BLDY)), effect);
      line[x] = color[0];
   }
}

static void random_scene(u32 mode, u32 objs, int effects, int windows)
{
   u32 i, off;

   /* Every index has a color of its own */
   for (i = 0; i < 512; i++)
      pal[i] = (u16)((i * 61 + 5) & 0x7FFF);

   /* A third of the pixels are transparent */
   for (i = 0; i < 0x18000; i++)
      vram[i] = (rnd(3) ? 1 + rnd(15) : 0) | (rnd(3) ? (1 + rnd(15)) << 4 : 0);

   memset(regs, 0, sizeof(regs));
   for (i = 0; i < 4; i++)
   {
      /* The map is anywhere in the first 64KB, with any tile numbers */
      u32 cnt = (rnd(0x10000) & 0xC0CF) | (rnd(29) << 8);
      if (i >= 2 && mode)
         cnt = (rnd(0x10000) & 0xE0CF) | (rnd(24) << 8);
      write_ioreg(IO_BGCNT(i), cnt);
      write_ioreg(IO_BGHOFS(i), rnd(512));
      write_ioreg(IO_BGVOFS(i), rnd(512));
   }
   for (i = 2; i < 4; i++)
   {
      /* It starts near the border of the screen, mostly */
      u32 at = IO_BGX(i);
      u32 x  = (rnd(256) - 64) * 256 + rnd(256);
      u32 y  = (rnd(256) - 64) * 256 + rnd(256);
      u32 rotate = rnd(2);
      write_ioreg(at,     x & 0xFFFF);
      write_ioreg(at + 2, (x >> 16) & 0xFFF);
      write_ioreg(at + 4, y & 0xFFFF);
      write_ioreg(at + 6, (y >> 16) & 0xFFF);
      write_ioreg(IO_BGPA(i),     rnd(3) ? (rnd(1024) - 512) & 0xFFFF : 0x100);
      write_ioreg(IO_BGPA(i) + 2, rotate ? (rnd(512) - 256) & 0xFFFF : 0);
      write_ioreg(IO_BGPA(i) + 4, rotate ? (rnd(512) - 256) & 0xFFFF : 0);
      write_ioreg(IO_BGPA(i) + 6, rnd(3) ? (rnd(1024) - 512) & 0xFFFF : 0x100);
   }
   write_ioreg(IO_MOSAIC, rnd(0x10000) & (rnd(4) ? 0xFFFF : 0xF0F0));

   off = rnd(5);     /* A layer that is off, for the effects */
   write_ioreg(IO_DISPCNT, (0x0F40 & ~(0x100 << off)) | (objs ? 0x1000 : 0) |
         mode | (mode >= 4 ? rnd(2) << 4 : 0));

   for (i = 0; i < 128; i++)
   {
      u32 kind = rnd(4) ? 0 : 1 + rnd(2);
      u32 a0 = rnd(256) | (kind << 10) | ((rnd(3) == 0) << 12) |
         (rnd(2) << 13) | (rnd(3) << 14);
      if (!rnd(4))
         a0 |= 0x100 | (rnd(2) << 9);
      if (i >= objs)
         a0 = 0x200;
      attrs[i * 4 + 0] = (a0);
      attrs[i * 4 + 1] = (rnd(0x10000));
      attrs[i * 4 + 2] = (rnd(0x10000));
      /* A part of a matrix */
      attrs[i * 4 + 3] = ((u16)((i & 3) == 0 || (i & 3) == 3 ?
               128 + rnd(256) : rnd(3) ? rnd(256) - 128 : 0));
   }

   /* A blend of all of the pixel and nothing of what is below it, or an effect
    * on the layer that is off. */
   write_ioreg(IO_BLDALPHA, 0x001E);
   write_ioreg(IO_BLDY, 7);
   switch (rnd(4))
   {
      case 0:  write_ioreg(IO_BLDCNT, 0x3F7F);                      break;
      case 1:  write_ioreg(IO_BLDCNT, 0x3F80 | ((1 << off) & 0xF)); break;
      case 2:  write_ioreg(IO_BLDCNT, 0x3FC0 | ((1 << off) & 0xF)); break;
      default: write_ioreg(IO_BLDCNT, 0x3F00);                      break;
   }

   if (effects)
   {
      write_ioreg(IO_BLDCNT,   rnd(0x4000));
      write_ioreg(IO_BLDALPHA, rnd(0x2000) & 0x1F1F);
      write_ioreg(IO_BLDY,     rnd(32));
      /* Without a 2nd target that is visible, or with nothing of its color */
      if (!rnd(4))
         write_ioreg(IO_BLDCNT, (read_ioreg(IO_BLDCNT) & 0xFF) | (0x100 << off));
      if (!rnd(4))
         write_ioreg(IO_BLDALPHA, 0x10 | rnd(16));
   }

   if (windows)
   {
      /* Any of the three, and with any layers */
      write_ioreg(IO_DISPCNT, read_ioreg(IO_DISPCNT) | ((1 + rnd(7)) << 13));
      for (i = 0; i < 2; i++)
      {
         u32 top = rnd(160), left = rnd(240);
         write_ioreg(IO_WIN0H + i * 2, (left << 8) | rnd(241));
         write_ioreg(IO_WIN0V + i * 2, (top << 8) | ((top + 1 + rnd(159)) % 161));
      }
      write_ioreg(IO_WININ,  rnd(0x10000) & 0x3F3F);
      write_ioreg(IO_WINOUT, rnd(0x10000) & 0x3F3F);
   }
}

/* Gives the scene to gba.c */
static void load_scene(void)
{
   u32 i;
   for (i = 0; i < 512; i++)
   {
      u16 *color = (u16*)paletteRAM + i, *attr = (u16*)oam + i;
      WRITE16LE(color, pal[i]);
      WRITE16LE(attr, attrs[i]);
   }
   for (i = 0; i < 0x56; i += 2)
      if (i != 0x04 && i != 0x06 && i != 0x4E)
         CPUUpdateRegister(i, regs[i >> 1]);
   /* Without the delay to enable backgrounds */
   CPUUpdateRegister(IO_DISPCNT, read_ioreg(IO_DISPCNT));
}

static void draw_line(u32 y)
{
#if THREADED_RENDERER
   int idx = threaded_renderer_idx;
   io_registers[REG_VCOUNT] = y;
   postRender();
   renderer_process_line(idx);
#else
   io_registers[REG_VCOUNT] = y;
#ifdef MSB_FIRST
   palette_native_sync(palette_native);
   oam_native_sync(oam_native);
#endif
   gfxDrawLine(0, renderfunc_mode, renderfunc_type);
#endif
}

/* Moves an object to another line, as programs do while the screen is drawn */
static void move_object(void)
{
   u32 i = rnd(128) * 4;
   u16 *attr = (u16*)oam + i;
   if ((attrs[i] & 0x300) == 0x200)
      return;
   attrs[i] = (u16)((attrs[i] & 0xFF00) | rnd(256));
   WRITE16LE(attr, attrs[i]);
}

static int check_scene(const char *what, u32 scene)
{
   static u16 line[240];
   u32 x, y;
   load_scene();
   for (y = 0; y < 160; y++)
   {
      if (y % 6 == 5 && (scene & 1))
         move_object();
      /* The order of the tiles of objects */
      if (y % 6 == 2 && (scene & 6) == 2)
      {
         write_ioreg(IO_DISPCNT, read_ioreg(IO_DISPCNT) ^ 0x40);
         CPUUpdateRegister(IO_DISPCNT, read_ioreg(IO_DISPCNT));
      }
      draw_line(y);
      /* A few of the lines, as the model takes its time */
      if (y % 13 != scene % 13)
         continue;
      model_line(y, line);
      for (x = 0; x < 240; x++)
      {
         u16 want = CONVERT_COLOR(line[x]);
         u16 got  = pix[y * PIX_BUFFER_SCREEN_WIDTH + x];
         if (got != want)
         {
            printf("FAIL %s, scene %u: %04x at %u,%u, should be %04x\n",
                  what, scene, got, x, y, want);
            return 1;
         }
      }
   }
   return 0;
}

#if THREADED_RENDERER
/* Changes a part of the memory that lines are drawn from, in one of the ways that
 * a program has: 1 KB at a time, which is all of the palette or OAM */
static void change_memory(u32 how, u32 address)
{
   u32 from = 0x02000000, i;

   switch (how)
   {
      case 0:
         doDMA(&from, &address, 4, 4, 0x100, 1);
         break;
      case 1:
         doDMA(&from, &address, 4, (u32)-4, 1, 0);
         break;
      case 2:
         for (i = 0; i < 0x400; i += 4)
            CPUWriteMemory(address + i, 0);
         break;
      case 3:
         for (i = 0; i < 0x400; i += 2)
            CPUWriteHalfWord(address + i, 0);
         break;
      case 4:
         for (i = 0; i < 0x400; i++)
            CPUWriteByte(address + i, 0);
         break;
      case 5:
         for (i = 0; i < 0x400; i += 4)
            armStore32(address + i, 0);
         break;
      case 6:
         for (i = 0; i < 0x400; i += 2)
            thumbStore16(address + i, 0);
         break;
      case 7:
         for (i = 0; i < 8; i++)
            bus.reg[i].I = 0;
         for (i = 0; i < 0x400; i += 32)
            blockStore(0xFF, address + i, &bus.reg[8].I, 0);
         break;
   }
}

/* What a program writes right after the start of H-Blank does not change the line
 * that a thread draws since then. */
static int check_threads(void)
{
   static const u32 places[4] =
      { 0x05000000, 0x07000000, 0x06000000, 0x06010000 };
   static u16 lines[160 * PIX_BUFFER_SCREEN_WIDTH];
   static u8 old_vram[0x20000], old_palette[0x400], old_oam[0x400];
   u32 scene, y, fails = 0;

   /* The memory map is made by CPUReset, which this test does not need */
   map[2].address = workRAM;
   map[2].mask = 0x3FFFF;
   map[5].address = paletteRAM;
   map[5].mask = 0x3FF;
   map[6].address = vram;
   map[6].mask = 0x1FFFF;
   map[7].address = oam;
   map[7].mask = 0x3FF;
   setDataTicks();
   memset(workRAM, 0, 0x400);
   g_threaded_renderer_enabled = 1;
   ThreadedRendererStart();
   for (scene = 0; scene < 64; scene++)
   {
      const u32 how   = scene % 8;
      const u32 place = places[(scene / 8) % 4];

      random_scene(scene % 6, 64, 1, 0);
      load_scene();
      for (y = 0; y < 160; y++)
      {
         io_registers[REG_VCOUNT] = y;
         postRender();
         VIDEO_SYNC();
      }
      memcpy(lines, pix, sizeof(lines));
      memcpy(old_vram, vram, sizeof(old_vram));
      memcpy(old_palette, paletteRAM, sizeof(old_palette));
      memcpy(old_oam, oam, sizeof(old_oam));

      load_scene();
      for (y = 0; y < 160; y++)
      {
         io_registers[REG_VCOUNT] = y;
         postRender();
         change_memory(how, place);
         VIDEO_SYNC();
         memcpy(vram, old_vram, sizeof(old_vram));
         memcpy(paletteRAM, old_palette, sizeof(old_palette));
         memcpy(oam, old_oam, sizeof(old_oam));
      }
      if (memcmp(lines, pix, sizeof(lines)))
      {
         printf("FAIL threads: a write of kind %u to %08x changed a line that was "
               "started\n", how, place);
         fails++;
      }
   }
   threaded_renderer_ready = 0;
   ThreadedRendererStop();
   g_threaded_renderer_enabled = 0;
   if (!fails)
      printf("ok   writes while a thread draws a line\n");
   return fails != 0;
}
#endif

/* What is kept of objects from one line to the next has to give the same picture as
 * to look at them again in each line, which happens if OAM changes. The time to draw
 * objects also ends in some lines, which the model does not know. */
static int check_kept_objects(void)
{
   static u16 kept[160][240];
   u32 scene, y;

   for (scene = 0; scene < SCENES; scene++)
   {
      random_scene(scene % 5, 127, 1, 1);
      load_scene();
      for (y = 0; y < 160; y++)
      {
         draw_line(y);
         memcpy(kept[y], pix + y * PIX_BUFFER_SCREEN_WIDTH, sizeof(kept[y]));
      }
      load_scene();
      for (y = 0; y < 160; y++)
      {
         /* The last one is disabled */
         u16 *attr = (u16*)oam + 127 * 4 + 1;
         WRITE16LE(attr, (u16)y);
         draw_line(y);
         if (!memcmp(kept[y], pix + y * PIX_BUFFER_SCREEN_WIDTH, sizeof(kept[y])))
            continue;
         printf("FAIL kept objects, scene %u: line %u\n", scene, y);
         return 1;
      }
   }
   printf("ok   kept objects\n");
   return 0;
}

int main(void)
{
   static const struct {
      const char *name; u32 mode, objs; int fx, windows;
   } tests[] = {
      { "text backgrounds",             0,   0, 0, 0 },
      { "text and affine backgrounds",  1,   0, 0, 0 },
      { "affine backgrounds",           2,   0, 0, 0 },
      { "bitmap, 240x160 colors",       3,   0, 0, 0 },
      { "bitmap, 240x160 palette",      4,   0, 0, 0 },
      { "bitmap, 160x128 colors",       5,   0, 0, 0 },
      { "a few objects",                0,  12, 0, 0 },
      { "many objects",                 0, 128, 0, 0 },
      { "objects over a bitmap",        4,  64, 0, 0 },
      { "effects, mode 0",              0,  64, 1, 0 },
      { "effects, mode 1",              1,  32, 1, 0 },
      { "effects, mode 2",              2,  64, 1, 0 },
      { "effects, mode 3",              3,  64, 1, 0 },
      { "effects, mode 4",              4,  64, 1, 0 },
      { "effects, mode 5",              5,  64, 1, 0 },
      { "windows, mode 0",              0,  12, 1, 1 },
      { "windows, mode 1",              1,  12, 1, 1 },
      { "windows, mode 2",              2,  12, 1, 1 },
      { "windows, mode 4",              4,  12, 1, 1 },
      { "windows over more objects",    0,  40, 1, 1 }
   };
   int failed = 0;
   u32 i, scene, x;

   if (!CPUSetupBuffers())
      return 1;
#if THREADED_RENDERER
   g_threaded_renderer_enabled = 0;
   ThreadedRendererStart();
#endif

   for (i = 0; i < sizeof(tests) / sizeof(tests[0]); i++)
   {
      int fails = 0;
      for (scene = 0; scene < SCENES; scene++)
      {
         random_scene(tests[i].mode, tests[i].objs, tests[i].fx,
               tests[i].windows);
         if (check_scene(tests[i].name, scene) && ++fails == 3)
            break;
      }
      if (!fails)
         printf("ok   %s\n", tests[i].name);
      failed += (fails != 0);
   }

   failed += check_kept_objects();

   /* Forced blank: a white line, whatever the scene has */
   write_ioreg(IO_DISPCNT, read_ioreg(IO_DISPCNT) | 0x80);
   load_scene();
   draw_line(80);
   for (x = 0; x < 240; x++)
      if (pix[80 * PIX_BUFFER_SCREEN_WIDTH + x] != CONVERT_COLOR(0x7FFF))
         break;
   printf("%s forced blank\n", x < 240 ? "FAIL" : "ok  ");
   failed += (x < 240);

#if THREADED_RENDERER
   failed += check_threads();
#endif

   CPUCleanUp();
   if (failed)
      printf("%d FAILED\n", failed);
   else
      printf("PASSED\n");
   return failed != 0;
}
