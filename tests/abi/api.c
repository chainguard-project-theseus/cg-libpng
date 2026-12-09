/*
 * tests/abi/api.c — call the exports of milestone M2 and print what they
 * return, one line each. ci/abi.sh runs it against cg-libpng and against
 * Wolfi's libpng and requires the two outputs to be identical.
 *
 * Each section covers a group of exports. A call that raises an error or a
 * warning prints it, so a difference in either shows too.
 */
#include <png.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <locale.h>
#include <sys/stat.h>

static void warn(png_structp p, png_const_charp m) { (void)p; printf("  warning: %s\n", m ? m : "(NULL)"); }
static void err(png_structp p, png_const_charp m) { printf("  error: %s\n", m ? m : "(NULL)"); longjmp(png_jmpbuf(p), 1); }

#define SECTION(name) printf("== %s\n", name)
#define SHOW(label, fmt, expr) printf("%s: " fmt "\n", label, expr)

/* A write struct and an info with the IHDR set. */
static void make(png_structp *p, png_infop *i, int ct, int depth)
{
   *p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   *i = png_create_info_struct(*p);
   png_set_IHDR(*p, *i, 4, 3, depth, ct, 0, 0, 0);
}

static void ihdr_getters(void)
{
   static const int cts[] = { 0, 2, 3, 4, 6 };
   unsigned k;
   SECTION("IHDR getters");
   for (k = 0; k < sizeof cts / sizeof cts[0]; k++)
   {
      png_structp p; png_infop i;
      make(&p, &i, cts[k], cts[k] == 3 ? 8 : 16);
      printf("color_type %d: color_type %u bit_depth %u filter %u compression %u channels %u\n",
         cts[k], png_get_color_type(p, i), png_get_bit_depth(p, i), png_get_filter_type(p, i),
         png_get_compression_type(p, i), png_get_channels(p, i));
      png_destroy_write_struct(&p, &i);
   }
   {
      png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop i = png_create_info_struct(p);
      printf("before IHDR: %u %u %u %u %u\n", png_get_color_type(p, i), png_get_bit_depth(p, i),
         png_get_filter_type(p, i), png_get_compression_type(p, i), png_get_channels(p, i));
      printf("NULL info: %u %u %u %u %u\n", png_get_color_type(p, NULL), png_get_bit_depth(p, NULL),
         png_get_filter_type(p, NULL), png_get_compression_type(p, NULL), png_get_channels(p, NULL));
      printf("NULL png: %u %u\n", png_get_color_type(NULL, i), png_get_channels(NULL, i));
      png_destroy_write_struct(&p, &i);
   }
}

static void phys_getters(void)
{
   static const struct { png_uint_32 x, y; int unit; } cases[] = {
      { 2835, 2835, 1 }, { 2835, 5670, 1 }, { 100, 50, 0 }, { 0, 7, 1 }, { 7, 0, 1 },
      { 0x7fffffffu, 0x7fffffffu, 1 }, { 0x80000000u, 1, 1 }, { 3937, 3937, 1 }, { 1, 1, 1 }
   };
   unsigned k;
   SECTION("pHYs getters");
   for (k = 0; k < sizeof cases / sizeof cases[0]; k++)
   {
      png_structp p; png_infop i;
      png_uint_32 rx = 111, ry = 222; int unit = 99;
      make(&p, &i, 2, 8);
      png_set_pHYs(p, i, cases[k].x, cases[k].y, cases[k].unit);
      printf("pHYs %u %u %d: x/m %u y/m %u both/m %u x/in %u y/in %u both/in %u aspect %.9g fixed %d\n",
         cases[k].x, cases[k].y, cases[k].unit,
         png_get_x_pixels_per_meter(p, i), png_get_y_pixels_per_meter(p, i), png_get_pixels_per_meter(p, i),
         png_get_x_pixels_per_inch(p, i), png_get_y_pixels_per_inch(p, i), png_get_pixels_per_inch(p, i),
         (double)png_get_pixel_aspect_ratio(p, i), (int)png_get_pixel_aspect_ratio_fixed(p, i));
      printf("  dpi all: %u x %u y %u unit %d\n", png_get_pHYs_dpi(p, i, &rx, &ry, &unit), rx, ry, unit);
      rx = 111; ry = 222;
      printf("  dpi x only: %u x %u y %u\n", png_get_pHYs_dpi(p, i, &rx, NULL, NULL), rx, ry);
      printf("  dpi no unit: %u x %u y %u\n", png_get_pHYs_dpi(p, i, &rx, &ry, NULL), rx, ry);
      printf("  dpi none: %u\n", png_get_pHYs_dpi(p, i, NULL, NULL, NULL));
      png_destroy_write_struct(&p, &i);
   }
   {
      png_structp p; png_infop i;
      make(&p, &i, 2, 8);
      printf("no pHYs: %u %u %u %u %.9g %d %u\n", png_get_x_pixels_per_meter(p, i), png_get_pixels_per_inch(p, i),
         png_get_x_pixels_per_inch(p, i), png_get_y_pixels_per_inch(p, i),
         (double)png_get_pixel_aspect_ratio(p, i), (int)png_get_pixel_aspect_ratio_fixed(p, i),
         png_get_pHYs_dpi(p, i, NULL, NULL, NULL));
      printf("NULL: %u %u %.9g\n", png_get_x_pixels_per_meter(NULL, i), png_get_pixels_per_inch(p, NULL),
         (double)png_get_pixel_aspect_ratio(NULL, NULL));
      png_destroy_write_struct(&p, &i);
   }
}

static void offs_getters(void)
{
   static const struct { png_int_32 x, y; int unit; } cases[] = {
      { 100, -200, 0 }, { 100, -200, 1 }, { 0, 0, 1 }, { 2147483647, -2147483647 - 1, 1 },
      { 12345678, 87654321, 1 }, { -1, 1, 0 }
   };
   unsigned k;
   SECTION("oFFs getters");
   for (k = 0; k < sizeof cases / sizeof cases[0]; k++)
   {
      png_structp p; png_infop i;
      make(&p, &i, 2, 8);
      png_set_oFFs(p, i, cases[k].x, cases[k].y, cases[k].unit);
      printf("oFFs %d %d %d: microns %d %d pixels %d %d\n", cases[k].x, cases[k].y, cases[k].unit,
         png_get_x_offset_microns(p, i), png_get_y_offset_microns(p, i),
         png_get_x_offset_pixels(p, i), png_get_y_offset_pixels(p, i));
      printf("  inches %.9g %.9g fixed %d %d\n", (double)png_get_x_offset_inches(p, i),
         (double)png_get_y_offset_inches(p, i), (int)png_get_x_offset_inches_fixed(p, i),
         (int)png_get_y_offset_inches_fixed(p, i));
      png_destroy_write_struct(&p, &i);
   }
   {
      png_structp p; png_infop i;
      make(&p, &i, 2, 8);
      printf("no oFFs: %d %d %d %d %.9g %d\n", png_get_x_offset_microns(p, i), png_get_y_offset_pixels(p, i),
         png_get_x_offset_microns(NULL, i), png_get_x_offset_pixels(p, NULL),
         (double)png_get_x_offset_inches(p, i), (int)png_get_y_offset_inches_fixed(p, i));
      png_destroy_write_struct(&p, &i);
   }
}

static void chunk_getters(void)
{
   png_structp p; png_infop i;
   double a[10]; unsigned k; png_uint_32 r;
   int unit; png_charp w, h; png_fixed_point fw, fh; double dw, dh;
   SECTION("cHRM, cLLI, mDCV and sCAL getters");
   make(&p, &i, 2, 8);
   for (k = 0; k < 10; k++) a[k] = -1;
   r = png_get_cHRM(p, i, &a[0], &a[1], &a[2], &a[3], &a[4], &a[5], &a[6], &a[7]);
   printf("cHRM unset: %u %.9g\n", r, a[0]);
   png_set_cHRM_fixed(p, i, 31270, 32900, 70800, 29200, 17000, 79700, 13100, 4600);
   r = png_get_cHRM(p, i, &a[0], &a[1], &a[2], &a[3], &a[4], &a[5], &a[6], &a[7]);
   printf("cHRM: %u %.9g %.9g %.9g %.9g %.9g %.9g %.9g %.9g\n", r, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
   printf("cHRM only white x: %u\n", png_get_cHRM(p, i, &a[0], NULL, NULL, NULL, NULL, NULL, NULL, NULL));
   r = png_get_cLLI(p, i, &a[0], &a[1]);
   printf("cLLI unset: %u\n", r);
   png_set_cLLI_fixed(p, i, 40000000, 12345);
   r = png_get_cLLI(p, i, &a[0], &a[1]);
   printf("cLLI: %u %.9g %.9g\n", r, a[0], a[1]);
   printf("cLLI only fall: %u\n", png_get_cLLI(p, i, NULL, &a[1]));
   r = png_get_mDCV(p, i, &a[0], &a[1], &a[2], &a[3], &a[4], &a[5], &a[6], &a[7], &a[8], &a[9]);
   printf("mDCV unset: %u\n", r);
   png_set_mDCV_fixed(p, i, 31270, 32900, 68000, 32000, 26500, 69000, 15000, 6000, 10000000, 50);
   r = png_get_mDCV(p, i, &a[0], &a[1], &a[2], &a[3], &a[4], &a[5], &a[6], &a[7], &a[8], &a[9]);
   printf("mDCV: %u %.9g %.9g %.9g %.9g %.9g %.9g %.9g %.9g %.9g %.9g\n", r, a[0], a[1], a[2], a[3], a[4],
      a[5], a[6], a[7], a[8], a[9]);
   {
      png_bytep exif;
      printf("png_get_eXIf: %u\n", png_get_eXIf(p, i, &exif));
   }
   r = png_get_sCAL_s(p, i, &unit, &w, &h);
   printf("sCAL_s unset: %u\n", r);
   r = png_get_sCAL_fixed(p, i, &unit, &fw, &fh);
   printf("sCAL_fixed unset: %u\n", r);
   png_set_sCAL(p, i, 2, 1.5, 0.0625);
   r = png_get_sCAL_s(p, i, &unit, &w, &h);
   printf("sCAL_s: %u unit %d width %s height %s\n", r, unit, w, h);
   r = png_get_sCAL_fixed(p, i, &unit, &fw, &fh);
   printf("sCAL_fixed: %u unit %d width %d height %d\n", r, unit, (int)fw, (int)fh);
   r = png_get_sCAL(p, i, &unit, &dw, &dh);
   printf("sCAL: %u unit %d %.9g %.9g\n", r, unit, dw, dh);
   png_destroy_write_struct(&p, &i);
}

static void byte_helpers(void)
{
   static const unsigned char be[4] = { 0xff, 0xfe, 0xfd, 0xfc };
   static const unsigned char zero[4] = { 0, 0, 0, 0 };
   static const unsigned char min[4] = { 0x80, 0, 0, 0 };
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   unsigned char buf[4];
   int start, num;
   SECTION("byte helpers and signature");
   printf("uint_16: %u %u %u\n", png_get_uint_16(be), png_get_uint_16(zero), png_get_uint_16(be + 2));
   printf("uint_32: %u %u\n", png_get_uint_32(be), png_get_uint_32(zero));
   printf("int_32: %d %d %d\n", png_get_int_32(be), png_get_int_32(zero), png_get_int_32(min));
   /* The exports, which png.h's macros otherwise stand in for. */
   printf("exported uint_16: %u %u %u\n", (png_get_uint_16)(be), (png_get_uint_16)(zero), (png_get_uint_16)(be + 2));
   printf("exported uint_32: %u %u\n", (png_get_uint_32)(be), (png_get_uint_32)(zero));
   printf("exported int_32: %d %d %d\n", (png_get_int_32)(be), (png_get_int_32)(zero), (png_get_int_32)(min));
   memset(buf, 0x55, sizeof buf);
   png_save_uint_16(buf, 0x1ffff);
   printf("save_uint_16: %02x %02x %02x %02x\n", buf[0], buf[1], buf[2], buf[3]);
   png_save_int_32(buf, -2);
   printf("save_int_32: %02x %02x %02x %02x\n", buf[0], buf[1], buf[2], buf[3]);
   png_save_int_32(buf, -2147483647 - 1);
   printf("save_int_32 min: %02x %02x %02x %02x\n", buf[0], buf[1], buf[2], buf[3]);
   for (start = -1; start < 10; start++)
      for (num = -1; num < 11; num++)
      {
         unsigned char t[16]; int dev;
         if (start < 0 || num < 0) { printf("sig_cmp %d %d: skipped (size_t)\n", start, num); continue; }
         memcpy(t, sig, 8);
         printf("sig_cmp %d %d same: %d", start, num, png_sig_cmp(t, (size_t)start, (size_t)num));
         for (dev = 0; dev < 8; dev++)
         {
            t[dev] ^= 0x20;
            { int c = png_sig_cmp(t, (size_t)start, (size_t)num); printf(" %d", (c > 0) - (c < 0)); }
            t[dev] ^= 0x20;
         }
         printf("\n");
      }
   printf("libpng_ver: %s\n", png_get_libpng_ver(NULL));
}


/* ---------------------------------------------------------------- messages */

static unsigned char mem[4096];
static size_t mem_len, mem_pos;
static int callback_mode;

static void mem_write(png_structp p, png_bytep d, size_t n)
{ (void)p; if (mem_len + n <= sizeof mem) memcpy(mem + mem_len, d, n); mem_len += n; }
static void mem_flush(png_structp p) { (void)p; }
static void mem_read(png_structp p, png_bytep d, size_t n)
{
   if (mem_pos + n > mem_len) png_error(p, "short read");
   memcpy(d, mem + mem_pos, n);
   mem_pos += n;
}

static void make_png_with_vpAg(void)
{
   png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop wi = png_create_info_struct(w);
   png_byte row[4] = { 1, 2, 3, 4 };
   mem_len = 0;
   if (setjmp(png_jmpbuf(w))) { png_destroy_write_struct(&w, &wi); return; }
   png_set_write_fn(w, NULL, mem_write, mem_flush);
   png_set_IHDR(w, wi, 4, 1, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
   png_write_info(w, wi);
   png_write_chunk(w, (png_const_bytep)"vpAg", (png_const_bytep)"data", 4);
   png_write_row(w, row);
   png_write_end(w, wi);
   png_destroy_write_struct(&w, &wi);
}

/* A write user transform that reports a depth other than the planned one:
   png_write_row refuses the row ("internal write transform logic error").
   With `depth` 8 it reports the planned depth and the row is written. */
static png_byte write_user_depth;
static void write_user_depth_fn(png_structp p, png_row_infop ri, png_bytep data)
{
   (void)p; (void)data;
   ri->pixel_depth = write_user_depth;
}

static void write_user_transform_depth(void)
{
   static const png_byte depths[] = { 8, 16, 4 };
   size_t k;
   printf("write user transform changing pixel_depth\n");
   for (k = 0; k < sizeof depths; k++) {
      png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop wi = png_create_info_struct(w);
      png_byte row[4] = { 1, 2, 3, 4 };
      printf(" pixel_depth %u:", depths[k]);
      mem_len = 0;
      write_user_depth = depths[k];
      if (setjmp(png_jmpbuf(w))) { png_destroy_write_struct(&w, &wi); continue; }
      png_set_write_fn(w, NULL, mem_write, mem_flush);
      png_set_write_user_transform_fn(w, write_user_depth_fn);
      png_set_IHDR(w, wi, 4, 1, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
      png_write_info(w, wi);
      png_write_row(w, row);
      png_write_end(w, wi);
      printf(" written, %zu bytes\n", mem_len);
      png_destroy_write_struct(&w, &wi);
   }
}

static int user_chunk(png_structp p, png_unknown_chunkp c)
{
   (void)c;
   switch (callback_mode)
   {
      case 0: png_chunk_warning(p, "chunk warning"); break;
      case 1: png_chunk_error(p, "chunk error"); break;
      case 2: case 3: png_chunk_benign_error(p, "chunk benign"); break;
      case 4: case 5: png_benign_error(p, "benign in chunk"); break;
      /* The callback changes the default and leaves the chunk unhandled:
         the default it set decides the "Saving unknown chunk" warnings. */
      case 6: png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_IF_SAFE, NULL, 0); return 0;
      case 7: png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_NEVER, NULL, 0); return 0;
      /* NULL messages: the chunk's name stands alone. */
      case 8: png_chunk_warning(p, NULL); break;
      case 9: png_chunk_error(p, NULL); break;
      case 10: case 11: png_chunk_benign_error(p, NULL); break;
      case 12: case 13: png_benign_error(p, NULL); break;
   }
   return 1;
}

static void read_with_callback(int mode)
{
   png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop ri = png_create_info_struct(r);
   callback_mode = mode;
   mem_pos = 0;
   printf("read callback mode %d\n", mode);
   if (setjmp(png_jmpbuf(r))) { png_destroy_read_struct(&r, &ri, NULL); return; }
   png_set_benign_errors(r, mode == 3 || mode == 5 || mode == 11 || mode == 13);
   png_set_read_user_chunk_fn(r, NULL, user_chunk);
   png_set_read_fn(r, NULL, mem_read);
   png_read_info(r, ri);
   printf("  read_info returned\n");
   png_destroy_read_struct(&r, &ri, NULL);
}

static void messages(void)
{
   int mode;
   SECTION("messages");
   make_png_with_vpAg();
   printf("png has %zu bytes\n", mem_len);
   for (mode = 0; mode < 14; mode++) read_with_callback(mode);
   for (mode = 0; mode < 12; mode++)
   {
      png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      printf("write struct mode %d\n", mode);
      if (setjmp(png_jmpbuf(p))) { png_destroy_write_struct(&p, NULL); continue; }
      switch (mode)
      {
         case 0: png_warning(p, "plain warning"); break;
         case 1: png_warning(p, ""); break;
         case 2: png_benign_error(p, "benign error"); break;
         case 3: png_set_benign_errors(p, 1); png_benign_error(p, "benign warn"); break;
         case 4: png_chunk_warning(p, "chunk warning, no chunk"); break;
         case 5: png_chunk_error(p, "chunk error, no chunk"); break;
         case 6: png_chunk_benign_error(p, "chunk benign, no chunk"); break;
         /* NULL messages outside a chunk reach the handlers as NULL. */
         case 7: png_benign_error(p, NULL); break;
         case 8: png_set_benign_errors(p, 1); png_benign_error(p, NULL); break;
         case 9: png_warning(p, NULL); break;
         case 10: png_chunk_warning(p, NULL); break;
         case 11: png_error(p, NULL); break;
      }
      printf("  returned\n");
      png_destroy_write_struct(&p, NULL);
   }
   {
      png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      volatile int val = 0;
      printf("png_longjmp:\n");
      val = setjmp(png_jmpbuf(p));
      if (val) printf("  setjmp returned %d\n", val);
      else png_longjmp(p, 7);
      png_destroy_write_struct(&p, NULL);
   }
}

/* ------------------------------------------------------------- conversions */

static void conversions(void)
{
   static const png_time good[] = {
      { 2026, 11, 9, 13, 5, 9 }, { 1999, 1, 1, 0, 0, 0 }, { 2000, 12, 31, 23, 59, 60 },
      { 65535, 6, 15, 12, 30, 30 }
   };
   static const png_time bad[] = { { 2026, 0, 9, 13, 5, 9 }, { 2026, 13, 9, 13, 5, 9 }, { 2026, 11, 32, 0, 0, 0 },
      { 2026, 11, 9, 24, 0, 0 }, { 2026, 11, 9, 1, 60, 0 }, { 2026, 11, 9, 1, 1, 61 } };
   static const long long times[] = { 0, 86400LL * 365, 951782400LL, 1700000000LL, -86400LL, 4102444800LL };
   unsigned k;
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   SECTION("time conversions");
   for (k = 0; k < sizeof good / sizeof good[0]; k++)
   {
      const char *s = png_convert_to_rfc1123(p, &good[k]);
      printf("rfc1123 good %u: %s\n", k, s ? s : "(null)");
   }
   for (k = 0; k < sizeof bad / sizeof bad[0]; k++)
   {
      const char *s = png_convert_to_rfc1123(p, &bad[k]);
      printf("rfc1123 bad %u: %s\n", k, s ? s : "(null)");
   }
   printf("rfc1123 NULL png: %s\n", png_convert_to_rfc1123(NULL, &good[0]) ? "text" : "(null)");
   for (k = 0; k < sizeof times / sizeof times[0]; k++)
   {
      png_time t;
      memset(&t, 0xee, sizeof t);
      png_convert_from_time_t(&t, (time_t)times[k]);
      printf("from_time_t %lld: %u-%u-%u %u:%u:%u\n", times[k], t.year, t.month, t.day, t.hour, t.minute, t.second);
   }
   {
      struct tm tmv; png_time t;
      memset(&tmv, 0, sizeof tmv);
      tmv.tm_year = 126; tmv.tm_mon = 10; tmv.tm_mday = 9; tmv.tm_hour = 13; tmv.tm_min = 5; tmv.tm_sec = 9;
      memset(&t, 0xee, sizeof t);
      png_convert_from_struct_tm(&t, &tmv);
      printf("from_struct_tm: %u-%u-%u %u:%u:%u\n", t.year, t.month, t.day, t.hour, t.minute, t.second);
      tmv.tm_year = 70000; tmv.tm_mon = 300; tmv.tm_mday = 300; tmv.tm_hour = 300; tmv.tm_min = 300; tmv.tm_sec = 300;
      png_convert_from_struct_tm(&t, &tmv);
      printf("from_struct_tm wrapped: %u-%u-%u %u:%u:%u\n", t.year, t.month, t.day, t.hour, t.minute, t.second);
   }
   png_destroy_write_struct(&p, NULL);
}

/* ------------------------------------------------- double and fixed setters */

static void double_setters(void)
{
   png_structp p; png_infop i;
   png_uint_32 r; png_fixed_point a[10]; png_uint_32 cll, fall, maxdl, mindl; int unit;
   png_fixed_point fw, fh; int intent; png_fixed_point g;
   static const double bad[] = { -1.0, 1e10, 214749.0, 214748.3647 };
   unsigned k;
   SECTION("double and fixed setters");
   make(&p, &i, 2, 8);
   png_set_cLLI(p, i, 1000.5, 2.25);
   r = png_get_cLLI_fixed(p, i, &cll, &fall);
   printf("cLLI(1000.5, 2.25): %u %u %u\n", r, cll, fall);
   png_set_cLLI(p, i, 1.00005, 2.00004);
   r = png_get_cLLI_fixed(p, i, &cll, &fall);
   printf("cLLI(1.00005, 2.00004) rounds: %u %u %u\n", r, cll, fall);
   png_set_cLLI(p, i, 0.0, 214748.3647);
   r = png_get_cLLI_fixed(p, i, &cll, &fall);
   printf("cLLI(0, max): %u %u %u\n", r, cll, fall);
   png_destroy_write_struct(&p, &i);
   for (k = 0; k < sizeof bad / sizeof bad[0]; k++)
   {
      make(&p, &i, 2, 8);
      printf("cLLI(%g):\n", bad[k]);
      if (setjmp(png_jmpbuf(p)) == 0) { png_set_cLLI(p, i, bad[k], 1.0); printf("  stored\n"); }
      png_destroy_write_struct(&p, &i);
   }
   make(&p, &i, 2, 8);
   png_set_mDCV(p, i, 0.3127, 0.329, 0.68, 0.32, 0.265, 0.69, 0.15, 0.06, 1000.0, 0.005);
   r = png_get_mDCV_fixed(p, i, &a[0], &a[1], &a[2], &a[3], &a[4], &a[5], &a[6], &a[7], &maxdl, &mindl);
   printf("mDCV: %u %d %d %d %d %d %d %d %d %u %u\n", r, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], maxdl, mindl);
   png_destroy_write_struct(&p, &i);
   make(&p, &i, 2, 8);
   printf("mDCV(bad white x):\n");
   if (setjmp(png_jmpbuf(p)) == 0) { png_set_mDCV(p, i, 40000.0, 0.329, 0.68, 0.32, 0.265, 0.69, 0.15, 0.06, 1000.0, 0.005); printf("  stored\n"); }
   png_destroy_write_struct(&p, &i);
   make(&p, &i, 2, 8);
   printf("mDCV(negative maxDL):\n");
   if (setjmp(png_jmpbuf(p)) == 0) { png_set_mDCV(p, i, 0.3, 0.3, 0.6, 0.3, 0.3, 0.6, 0.1, 0.1, -1.0, 0.0); printf("  stored\n"); }
   png_destroy_write_struct(&p, &i);
   make(&p, &i, 2, 8);
   png_set_eXIf(p, i, NULL);
   {
      static const struct { int unit; const char *w, *h; } sc[] = {
         { 1, "1.5", "2" }, { 2, "1e3", "+.5" }, { 0, "1", "1" }, { 3, "1", "1" }, { 1, "", "1" },
         { 1, "-1", "1" }, { 1, "1", "" }, { 1, "1x", "1" }, { 1, NULL, "1" }, { 1, "1", NULL }
      };
      for (k = 0; k < sizeof sc / sizeof sc[0]; k++)
      {
         png_charp w2, h2; int u2;
         png_structp q; png_infop qi;
         make(&q, &qi, 2, 8);
         printf("sCAL_s %d %s %s:\n", sc[k].unit, sc[k].w ? sc[k].w : "(null)", sc[k].h ? sc[k].h : "(null)");
         if (setjmp(png_jmpbuf(q)) == 0)
         {
            png_set_sCAL_s(q, qi, sc[k].unit, sc[k].w, sc[k].h);
            r = png_get_sCAL_s(q, qi, &u2, &w2, &h2);
            printf("  %u %d %s %s\n", r, u2, r ? w2 : "", r ? h2 : "");
         }
         png_destroy_write_struct(&q, &qi);
      }
      {
         static const png_fixed_point fx[][2] = { { 150000, 250000 }, { 1, 99999 }, { 100000, 100000 }, { 0, 5 }, { 5, 0 },
            { -3, 4 }, { 2147483647, 1 }, { 12345, 678900 } };
         for (k = 0; k < sizeof fx / sizeof fx[0]; k++)
         {
            png_charp w2, h2; int u2;
            png_structp q; png_infop qi;
            make(&q, &qi, 2, 8);
            printf("sCAL_fixed %d %d:\n", (int)fx[k][0], (int)fx[k][1]);
            if (setjmp(png_jmpbuf(q)) == 0)
            {
               png_set_sCAL_fixed(q, qi, 1, fx[k][0], fx[k][1]);
               r = png_get_sCAL_s(q, qi, &u2, &w2, &h2);
               printf("  %u %s %s\n", r, r ? w2 : "", r ? h2 : "");
               r = png_get_sCAL_fixed(q, qi, &u2, &fw, &fh);
               printf("  fixed %u %d %d\n", r, (int)fw, (int)fh);
            }
            png_destroy_write_struct(&q, &qi);
         }
      }
   }
   png_destroy_write_struct(&p, &i);
   make(&p, &i, 2, 8);
   png_set_sRGB_gAMA_and_cHRM(p, i, 1);
   r = png_get_sRGB(p, i, &intent);
   printf("sRGB_gAMA_and_cHRM: sRGB %u %d", r, intent);
   r = png_get_gAMA_fixed(p, i, &g);
   printf(" gAMA %u %d", r, (int)g);
   r = png_get_cHRM_fixed(p, i, &a[0], &a[1], &a[2], &a[3], &a[4], &a[5], &a[6], &a[7]);
   printf(" cHRM %u %d %d %d %d %d %d %d %d\n", r, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
   png_set_sRGB_gAMA_and_cHRM(NULL, i, 1);
   png_set_sRGB_gAMA_and_cHRM(p, NULL, 1);
   png_destroy_write_struct(&p, &i);
   (void)unit;
}

/* --------------------------------------------------------- limits and misc */

static void limits_and_misc(void)
{
   png_structp p; png_infop i;
   png_color pal[256]; unsigned k, h = 0; int depth;
   SECTION("limits, validity, rows and the rest");
   p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   i = png_create_info_struct(p);
   printf("cache max default %u malloc max default %zu\n", png_get_chunk_cache_max(p), (size_t)png_get_chunk_malloc_max(p));
   png_set_chunk_cache_max(p, 5);
   png_set_chunk_malloc_max(p, 1234);
   printf("after set: %u %zu\n", png_get_chunk_cache_max(p), (size_t)png_get_chunk_malloc_max(p));
   png_set_chunk_cache_max(p, 0);
   png_set_chunk_malloc_max(p, 0);
   printf("after zero: %u %d\n", png_get_chunk_cache_max(p), png_get_chunk_malloc_max(p) == (png_alloc_size_t)-1);
   printf("mng: %u %u %u %u\n", png_permit_mng_features(p, 0), png_permit_mng_features(p, 0xff),
      png_permit_mng_features(p, 1), png_permit_mng_features(NULL, 5));
   printf("palette max: %d", png_get_palette_max(p, i));
   png_set_check_for_invalid_index(p, 1);
   printf(" %d", png_get_palette_max(p, i));
   png_set_check_for_invalid_index(p, 0);
   printf(" %d", png_get_palette_max(p, i));
   printf(" %d %d\n", png_get_palette_max(NULL, i), png_get_palette_max(p, NULL));
   {
      int nb;
      for (nb = -1; nb <= 9; nb++)
      {
         png_structp q = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
         printf("sig_bytes %d:", nb);
         if (setjmp(png_jmpbuf(q)) == 0) { png_set_sig_bytes(q, nb); printf(" ok"); }
         printf("\n");
         png_destroy_write_struct(&q, NULL);
      }
   }
   png_set_IHDR(p, i, 4, 3, 8, 2, 0, 0, 0);
   png_set_pHYs(p, i, 1, 2, 1);
   png_set_oFFs(p, i, 1, 2, 1);
   printf("valid before: %x\n", png_get_valid(p, i, 0xffffffffu));
   png_set_invalid(p, i, PNG_INFO_pHYs);
   printf("valid after pHYs cleared: %x\n", png_get_valid(p, i, 0xffffffffu));
   png_set_invalid(p, i, 0);
   png_set_invalid(NULL, i, PNG_INFO_oFFs);
   png_set_invalid(p, NULL, PNG_INFO_oFFs);
   printf("valid after no-ops: %x\n", png_get_valid(p, i, 0xffffffffu));
   {
      png_bytepp rows = (png_bytepp)png_malloc(p, 3 * sizeof(png_bytep));
      int r;
      for (r = 0; r < 3; r++) { rows[r] = (png_bytep)png_malloc(p, 12); memset(rows[r], r, 12); }
      png_set_rows(p, i, rows);
      printf("set_rows: same %d valid %x\n", png_get_rows(p, i) == rows, png_get_valid(p, i, PNG_INFO_IDAT));
      png_data_freer(p, i, PNG_DESTROY_WILL_FREE_DATA, PNG_FREE_ROWS);
      png_set_rows(p, i, rows);
      printf("same rows again: %d\n", png_get_rows(p, i) == rows);
      png_free_data(p, i, PNG_FREE_ROWS, 0);
      printf("after free: rows %s valid %x\n", png_get_rows(p, i) ? "kept" : "NULL", png_get_valid(p, i, PNG_INFO_IDAT));
   }
   {
      png_byte row0[12] = { 0 };
      png_bytep rows[1];
      rows[0] = row0;
      png_data_freer(p, i, PNG_USER_WILL_FREE_DATA, PNG_FREE_ROWS);
      png_set_rows(p, i, rows);
      png_free_data(p, i, PNG_FREE_ROWS, 0);
      printf("user rows after free_data: %s\n", png_get_rows(p, i) == rows ? "kept" : "gone");
      png_set_rows(p, i, NULL);
      printf("set_rows NULL: %s valid %x\n", png_get_rows(p, i) ? "kept" : "NULL", png_get_valid(p, i, PNG_INFO_IDAT));
   }
   {
      png_structp q = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop qi = png_create_info_struct(q);
      printf("data_freer 3:\n");
      if (setjmp(png_jmpbuf(q)) == 0) { png_data_freer(q, qi, 3, PNG_FREE_ROWS); printf("  returned\n"); }
      png_data_freer(NULL, qi, 1, 1);
      png_destroy_write_struct(&q, &qi);
   }
   {
      static const int locs[] = { 1, 2, 4, 8, 3, 0, 6, 16, 12 };
      png_unknown_chunk uc[2];
      png_unknown_chunkp got;
      memset(uc, 0, sizeof uc);
      memcpy(uc[0].name, "vpAg", 5); uc[0].location = PNG_HAVE_IHDR;
      memcpy(uc[1].name, "prVt", 5); uc[1].location = PNG_AFTER_IDAT;
      png_set_unknown_chunks(p, i, uc, 2);
      for (k = 0; k < sizeof locs / sizeof locs[0]; k++)
      {
         printf("unknown location %d:", locs[k]);
         if (setjmp(png_jmpbuf(p)) == 0) png_set_unknown_chunk_location(p, i, 1, locs[k]);
         png_get_unknown_chunks(p, i, &got);
         printf(" chunk 1 %u\n", got[1].location);
      }
      png_set_unknown_chunk_location(p, i, -1, 1);
      png_set_unknown_chunk_location(p, i, 2, 1);
      png_get_unknown_chunks(p, i, &got);
      printf("out of range: %u %u\n", got[0].location, got[1].location);
   }
   {
      static const png_byte keep[] = { 'v', 'p', 'A', 'g', 0, 's', 'T', 'E', 'R', 0 };
      png_structp q = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      printf("handle_as_unknown: %d %d", png_handle_as_unknown(q, (png_const_bytep)"vpAg"), png_handle_as_unknown(NULL, (png_const_bytep)"vpAg"));
      png_set_keep_unknown_chunks(q, PNG_HANDLE_CHUNK_ALWAYS, keep, 2);
      printf(" %d %d %d %d\n", png_handle_as_unknown(q, (png_const_bytep)"vpAg"), png_handle_as_unknown(q, (png_const_bytep)"sTER"),
         png_handle_as_unknown(q, (png_const_bytep)"IDAT"), png_handle_as_unknown(q, NULL));
      printf("reset_zstream: %d %d\n", png_reset_zstream(NULL), png_reset_zstream(q));
      png_destroy_read_struct(&q, NULL, NULL);
   }
   for (depth = 0; depth <= 16; depth++)
   {
      memset(pal, 0x77, sizeof pal);
      png_build_grayscale_palette(depth, pal);
      h = 0;
      for (k = 0; k < sizeof pal; k++) h = h * 31 + ((unsigned char *)pal)[k];
      printf("grayscale palette %d: %08x first %u %u %u last-set %u\n", depth, h, pal[0].red, pal[1].red, pal[1].blue, pal[255].red);
   }
   png_build_grayscale_palette(8, NULL);
   {
      png_infop zero = NULL, made;
      png_info_init_3(&zero, 100);
      printf("info_init_3 on a NULL info: %s\n", zero ? "set" : "NULL");
      made = png_create_info_struct(p);
      png_set_pHYs(p, made, 1, 2, 1);
      printf("info_init_3 before: valid %x", png_get_valid(p, made, 0xffffffffu));
      png_info_init_3(&made, (size_t)1 << 20);
      printf(" after: valid %x\n", png_get_valid(p, made, 0xffffffffu));
      png_destroy_info_struct(p, &made);
   }
   png_destroy_write_struct(&p, &i);
}

/* ------------------------------------------------------- write configuration */

static unsigned char cap[1 << 17];
static size_t cap_len, flush_calls;

static void cap_write(png_structp p, png_bytep d, size_t n)
{ (void)p; if (cap_len + n <= sizeof cap) memcpy(cap + cap_len, d, n); cap_len += n; }
static void cap_flush(png_structp p) { (void)p; flush_calls++; }

static unsigned long long fnv64(const unsigned char *p, size_t n)
{
   unsigned long long h = 14695981039346656037ULL;
   while (n--) { h ^= *p++; h *= 1099511628211ULL; }
   return h;
}

static void report_cap(const char *label)
{ printf("%s: %zu bytes %016llx flushes %zu\n", label, cap_len, fnv64(cap, cap_len < sizeof cap ? cap_len : sizeof cap), flush_calls); }

/* A 24 by 20 RGB image of a gradient with some noise. */
static void fill_row(png_byte *row, int y, int w)
{
   int x;
   for (x = 0; x < w * 3; x++) row[x] = (png_byte)((x * 7 + y * 13 + ((x * y) >> 2)) & 0xff);
}

static void write_with(const char *label, int variant)
{
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   png_byte row[24 * 3];
   int y;
   cap_len = 0; flush_calls = 0;
   printf("%s\n", label);
   if (setjmp(png_jmpbuf(p))) { report_cap("  failed"); png_destroy_write_struct(&p, &i); return; }
   png_set_write_fn(p, NULL, cap_write, cap_flush);
   png_set_IHDR(p, i, 24, 20, 8, PNG_COLOR_TYPE_RGB, 0, 0, 0);
   switch (variant)
   {
      case 1: png_set_compression_level(p, 0); break;
      case 2: png_set_compression_level(p, 1); break;
      case 3: png_set_compression_level(p, 9); break;
      case 4: png_set_compression_mem_level(p, 1); break;
      case 5: png_set_compression_mem_level(p, 9); break;
      case 6: png_set_compression_strategy(p, 0); break;
      case 7: png_set_compression_strategy(p, 1); break;
      case 8: png_set_compression_strategy(p, 2); break;
      case 9: png_set_compression_strategy(p, 3); break;
      case 10: png_set_compression_strategy(p, 4); break;
      case 11: png_set_compression_window_bits(p, 8); break;
      case 12: png_set_compression_window_bits(p, 7); break;
      case 13: png_set_compression_window_bits(p, 16); break;
      case 14: png_set_compression_window_bits(p, 12); break;
      case 15: png_set_compression_method(p, 8); break;
      case 16: png_set_compression_method(p, 7); break;
      case 17: png_set_compression_buffer_size(p, 6); break;
      case 18: png_set_compression_buffer_size(p, 100); break;
      case 19: png_set_compression_buffer_size(p, 1 << 20); break;
      case 20: png_set_compression_buffer_size(p, 5); break;
      case 21: png_set_compression_buffer_size(p, 0); break;
      case 22: png_set_compression_buffer_size(p, (size_t)1 << 31); break;
      case 23: png_set_compression_buffer_size(p, 7); printf("  get %zu\n", png_get_compression_buffer_size(p)); break;
      case 24: png_set_compression_level(p, 9); png_set_compression_strategy(p, 1); png_set_compression_window_bits(p, 9); break;
      case 25: png_set_compression_level(p, 99); break;
      case 26: png_set_compression_mem_level(p, 99); break;
      case 27: png_set_compression_strategy(p, 99); break;
   }
   png_write_info(p, i);
   for (y = 0; y < 20; y++) { fill_row(row, y, 24); png_write_row(p, row); if (variant == 28 && y == 5) png_set_compression_buffer_size(p, 50); }
   if (variant == 28) printf("  get %zu\n", png_get_compression_buffer_size(p));
   png_write_end(p, i);
   report_cap("  wrote");
   png_destroy_write_struct(&p, &i);
}

/* A row wider than deflate takes in one call: a 7000 by 1 RGB image of
   noise (21001 bytes of image data). At level 9 with a 512 byte window
   zlib takes about 17000 bytes of it at a time and leaves the rest for
   the next call. Variant 0 stores (level 0) into 6 byte buffers, 1
   compresses at level 9 with a 512 byte window into 6 byte buffers, 2 the
   same into 100 byte buffers. */
static void write_wide_with(const char *label, int variant)
{
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   static png_byte row[7000 * 3];
   int y, x;
   unsigned long s = 7;
   cap_len = 0; flush_calls = 0;
   printf("%s\n", label);
   if (setjmp(png_jmpbuf(p))) { report_cap("  failed"); png_destroy_write_struct(&p, &i); return; }
   png_set_write_fn(p, NULL, cap_write, cap_flush);
   png_set_IHDR(p, i, 7000, 1, 8, PNG_COLOR_TYPE_RGB, 0, 0, 0);
   png_set_filter(p, 0, PNG_FILTER_NONE);
   if (variant == 0) png_set_compression_level(p, 0);
   else { png_set_compression_level(p, 9); png_set_compression_window_bits(p, 9); }
   png_set_compression_buffer_size(p, variant == 2 ? 100 : 6);
   png_write_info(p, i);
   for (y = 0; y < 1; y++) { for (x = 0; x < 7000 * 3; x++) { s = (s * 1103515245UL + 12345UL) & 0xffffffffUL; row[x] = (png_byte)(s >> 16); } png_write_row(p, row); }
   png_write_end(p, i);
   report_cap("  wrote");
   png_destroy_write_struct(&p, &i);
}

static void write_text_with(const char *label, int variant)
{
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   png_byte row[24 * 3];
   char text[3000];
   png_text t;
   int y;
   for (y = 0; y < 2999; y++) text[y] = (char)('a' + (y * y + y / 7) % 26);
   text[2999] = 0;
   cap_len = 0; flush_calls = 0;
   printf("%s\n", label);
   if (setjmp(png_jmpbuf(p))) { report_cap("  failed"); png_destroy_write_struct(&p, &i); return; }
   png_set_write_fn(p, NULL, cap_write, cap_flush);
   png_set_IHDR(p, i, 24, 1, 8, PNG_COLOR_TYPE_RGB, 0, 0, 0);
   memset(&t, 0, sizeof t);
   t.compression = PNG_TEXT_COMPRESSION_zTXt; t.key = "Comment"; t.text = text; t.text_length = strlen(text);
   png_set_text(p, i, &t, 1);
   switch (variant)
   {
      case 1: png_set_text_compression_level(p, 0); break;
      case 2: png_set_text_compression_level(p, 9); break;
      case 3: png_set_text_compression_mem_level(p, 1); break;
      case 4: png_set_text_compression_window_bits(p, 8); break;
      case 5: png_set_text_compression_window_bits(p, 7); break;
      case 6: png_set_text_compression_window_bits(p, 20); break;
      case 7: png_set_text_compression_method(p, 8); break;
      case 8: png_set_text_compression_method(p, 3); break;
      case 9: png_set_text_compression_strategy(p, 1); break;
      case 10: png_set_compression_level(p, 0); break; /* the image setting leaves the text alone */
   }
   png_write_info(p, i);
   fill_row(row, 0, 24);
   png_write_row(p, row);
   png_write_end(p, i);
   report_cap("  wrote");
   png_destroy_write_struct(&p, &i);
}

static void write_filter_with(const char *label, int method, int filters, int when)
{
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   png_byte row[24 * 3];
   int y;
   cap_len = 0; flush_calls = 0;
   printf("%s\n", label);
   if (setjmp(png_jmpbuf(p))) { report_cap("  failed"); png_destroy_write_struct(&p, &i); return; }
   png_set_write_fn(p, NULL, cap_write, cap_flush);
   png_set_IHDR(p, i, 24, 20, 8, PNG_COLOR_TYPE_RGB, 0, 0, 0);
   if (when == 0) png_set_filter(p, method, filters);
   if (when == 2) png_permit_mng_features(p, PNG_FLAG_MNG_FILTER_64);
   if (when == 2) png_set_filter(p, method, filters);
   png_write_info(p, i);
   for (y = 0; y < 20; y++)
   {
      if (when == 1 && y == 3) png_set_filter(p, method, filters);
      fill_row(row, y, 24);
      png_write_row(p, row);
   }
   png_write_end(p, i);
   report_cap("  wrote");
   png_destroy_write_struct(&p, &i);
}

static void write_filter_when_started(void)
{
   /* Start with no previous-row filter, then ask for one: a warning. */
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   png_byte row[24 * 3];
   int y;
   cap_len = 0;
   printf("filter widened after the start\n");
   if (setjmp(png_jmpbuf(p))) { report_cap("  failed"); png_destroy_write_struct(&p, &i); return; }
   png_set_write_fn(p, NULL, cap_write, cap_flush);
   png_set_IHDR(p, i, 24, 20, 8, PNG_COLOR_TYPE_RGB, 0, 0, 0);
   png_set_filter(p, PNG_FILTER_TYPE_BASE, PNG_FILTER_SUB);
   png_write_info(p, i);
   for (y = 0; y < 20; y++)
   {
      if (y == 2) png_set_filter(p, PNG_FILTER_TYPE_BASE, PNG_FILTER_UP | PNG_FILTER_SUB);
      if (y == 6) png_set_filter(p, PNG_FILTER_TYPE_BASE, PNG_ALL_FILTERS);
      fill_row(row, y, 24);
      png_write_row(p, row);
   }
   png_write_end(p, i);
   report_cap("  wrote");
   png_destroy_write_struct(&p, &i);
}

static void write_flush_with(const char *label, int nrows, int manual)
{
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   png_byte row[24 * 3];
   int y;
   cap_len = 0; flush_calls = 0;
   printf("%s\n", label);
   if (setjmp(png_jmpbuf(p))) { report_cap("  failed"); png_destroy_write_struct(&p, &i); return; }
   png_set_write_fn(p, NULL, cap_write, cap_flush);
   png_set_IHDR(p, i, 24, 20, 8, PNG_COLOR_TYPE_RGB, 0, 0, 0);
   png_set_flush(p, nrows);
   if (manual) png_write_flush(p);
   png_write_info(p, i);
   if (manual) png_write_flush(p);
   for (y = 0; y < 20; y++)
   {
      fill_row(row, y, 24);
      png_write_row(p, row);
      if (manual && y % 7 == 3) png_write_flush(p);
   }
   png_write_flush(p);
   png_write_end(p, i);
   png_write_flush(p);
   report_cap("  wrote");
   png_destroy_write_struct(&p, &i);
}

static void write_image_with(const char *label, int interlace, int whole)
{
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   png_byte rows[20][24 * 3];
   png_bytep ptrs[20];
   int y, pass, passes;
   cap_len = 0; flush_calls = 0;
   for (y = 0; y < 20; y++) { fill_row(rows[y], y, 24); ptrs[y] = rows[y]; }
   printf("%s\n", label);
   if (setjmp(png_jmpbuf(p))) { report_cap("  failed"); png_destroy_write_struct(&p, &i); return; }
   png_set_write_fn(p, NULL, cap_write, cap_flush);
   png_set_IHDR(p, i, 24, 20, 8, PNG_COLOR_TYPE_RGB, interlace ? PNG_INTERLACE_ADAM7 : 0, 0, 0);
   png_write_info(p, i);
   if (whole) png_write_image(p, ptrs);
   else
   {
      passes = png_set_interlace_handling(p);
      for (pass = 0; pass < passes; pass++) for (y = 0; y < 20; y++) png_write_row(p, ptrs[y]);
   }
   png_write_end(p, i);
   report_cap("  wrote");
   png_destroy_write_struct(&p, &i);
}

/* An Adam7 image written without png_set_interlace_handling: the
   application writes each pass's rows of the pass's pixels itself, and
   libpng moves to the next pass that has pixels when one ends
   (png_write_finish_row's loop). The sizes include images with empty
   passes (1 x 1 has only pass 0; 3 x 3 has no pass 1; 5 x 2 and 2 x 5
   have empty rows or columns). */
static void write_adam7_pass_rows(void)
{
   static const int sizes[][2] = { { 1, 1 }, { 3, 3 }, { 5, 2 }, { 2, 5 }, { 4, 1 }, { 9, 9 }, { 24, 20 } };
   unsigned k;
   SECTION("Adam7 written by pass rows, without interlace handling");
   for (k = 0; k < sizeof sizes / sizeof sizes[0]; k++)
   {
      int w = sizes[k][0], h = sizes[k][1], pass, y;
      png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop i = png_create_info_struct(p);
      png_byte row[24 * 3];
      cap_len = 0; flush_calls = 0;
      printf("%d x %d:", w, h);
      if (setjmp(png_jmpbuf(p))) { report_cap("  failed"); png_destroy_write_struct(&p, &i); continue; }
      png_set_write_fn(p, NULL, cap_write, cap_flush);
      png_set_IHDR(p, i, (png_uint_32)w, (png_uint_32)h, 8, PNG_COLOR_TYPE_RGB, PNG_INTERLACE_ADAM7, 0, 0);
      png_write_info(p, i);
      for (pass = 0; pass < 7; pass++)
      {
         png_uint_32 cols = PNG_PASS_COLS((png_uint_32)w, pass), nrows = PNG_PASS_ROWS((png_uint_32)h, pass);
         if (cols == 0 || nrows == 0) continue;
         printf(" [pass %d at %u/%u]", pass, png_get_current_pass_number(p), png_get_current_row_number(p));
         for (y = 0; y < (int)nrows; y++) { fill_row(row, y * 7 + pass, (int)cols); png_write_row(p, row); }
      }
      printf(" end %u/%u\n", png_get_current_pass_number(p), png_get_current_row_number(p));
      png_write_end(p, i);
      report_cap("  wrote");
      png_destroy_write_struct(&p, &i);
   }
}

/* Palette images whose largest index written is at, or past, the end of
   the palette: png_write_row's index check (on by default, off with
   png_set_check_for_invalid_index(p, 0)) and png_write_end's "Wrote
   palette index exceeding num_palette", as an error (a write struct's
   default) and, with png_set_benign_errors(p, 1), as a warning. */
static void write_palette_index_past(void)
{
   /* depth, num_palette, check (1 default, 0 off), benign errors (0
      default, 1 warnings) */
   static const int cases[][4] = {
      { 8, 6, 1, 0 }, { 8, 5, 1, 0 }, { 8, 5, 0, 0 }, { 8, 5, 1, 1 },
      { 2, 4, 1, 0 }, { 2, 3, 1, 0 }, { 2, 3, 0, 0 }, { 4, 1, 1, 0 },
      { 2, 3, 1, 1 },
   };
   unsigned k;
   SECTION("palette indexes past the palette, written");
   for (k = 0; k < sizeof cases / sizeof cases[0]; k++)
   {
      int depth = cases[k][0], n = cases[k][1], y, x;
      png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop i = png_create_info_struct(p);
      png_color pal[6];
      png_byte row[8];
      memset(pal, 0, sizeof pal);
      cap_len = 0; flush_calls = 0;
      printf("depth %d palette %d check %d benign %d:\n", depth, n, cases[k][2], cases[k][3]);
      if (setjmp(png_jmpbuf(p)))
      {
         printf("  palette max %d\n", png_get_palette_max(p, i));
         report_cap("  failed");
         png_destroy_write_struct(&p, &i);
         continue;
      }
      png_set_write_fn(p, NULL, cap_write, cap_flush);
      if (cases[k][2] == 0) png_set_check_for_invalid_index(p, 0);
      if (cases[k][3] == 1) png_set_benign_errors(p, 1);
      png_set_IHDR(p, i, 8, 3, depth, PNG_COLOR_TYPE_PALETTE, PNG_INTERLACE_NONE, 0, 0);
      png_set_PLTE(p, i, pal, n);
      png_write_info(p, i);
      for (y = 0; y < 3; y++)
      {
         /* Indexes 0 to 5 (to 3 at 2 bits), the largest on the last row. */
         int top = depth == 8 ? 5 : 3, v;
         memset(row, 0, sizeof row);
         for (x = 0; x < 8; x++)
         {
            v = y == 2 && x == 6 ? top : x % 2;
            if (depth == 8) row[x] = (png_byte)v;
            else if (depth == 4) row[x / 2] |= (png_byte)(v << (4 - 4 * (x % 2)));
            else row[x / 4] |= (png_byte)(v << (6 - 2 * (x % 4)));
         }
         png_write_row(p, row);
      }
      printf("  palette max %d\n", png_get_palette_max(p, i));
      png_write_end(p, i);
      report_cap("  wrote");
      png_destroy_write_struct(&p, &i);
   }
}

static void write_chunks_by_hand(void)
{
   static const int sigs[] = { 0, 1, 3, 7, 8, 9 };
   unsigned k;
   SECTION("chunks and the signature by hand");
   for (k = 0; k < sizeof sigs / sizeof sigs[0]; k++)
   {
      png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      cap_len = 0; flush_calls = 0;
      printf("sig_bytes %d:\n", sigs[k]);
      if (setjmp(png_jmpbuf(p)) == 0)
      {
         png_set_write_fn(p, NULL, cap_write, cap_flush);
         png_set_sig_bytes(p, sigs[k]);
         png_write_sig(p);
         png_write_chunk_start(p, (png_const_bytep)"tEXt", 10);
         png_write_chunk_data(p, (png_const_bytep)"Title", 5);
         png_write_chunk_data(p, NULL, 3);
         png_write_chunk_data(p, (png_const_bytep)"", 0);
         png_write_chunk_data(p, (png_const_bytep)"\0abcd", 5);
         png_write_chunk_end(p);
         png_write_chunk_start(p, (png_const_bytep)"IEND", 0);
         png_write_chunk_end(p);
      }
      report_cap("  wrote");
      png_destroy_write_struct(&p, NULL);
   }
   png_write_chunk_start(NULL, (png_const_bytep)"tEXt", 1);
   png_write_chunk_data(NULL, (png_const_bytep)"x", 1);
   png_write_chunk_end(NULL);
   printf("NULL png_ptr: returned\n");
}

/* Every ancillary chunk the writer knows, in one stream, so the bytes of each
   chunk writer are compared with upstream's. */
static void write_chunks_with(const char *label, int variant)
{
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   png_byte row[24 * 3];
   png_color pal[4] = { {0, 0, 0}, {255, 0, 0}, {0, 255, 0}, {0, 0, 255} };
   png_byte trans[3] = { 255, 128, 7 };
   png_uint_16 hist[4] = { 10, 20, 30, 40 };
   png_color_16 bkgd; png_color_8 sbit; png_time mod_time;
   png_sPLT_entry entries[3]; png_sPLT_t splt;
   png_text t[3];
   png_charp params[2] = { (png_charp)"1.0e0", (png_charp)"65.535e3" };
   png_byte exif[12] = { 'M', 'M', 0, 42, 0, 0, 0, 8, 0, 0, 0, 0 };
   png_byte profile[132];
   png_unknown_chunk uc;
   int y, w = 24;
   cap_len = 0; flush_calls = 0;
   printf("%s\n", label);
   if (setjmp(png_jmpbuf(p))) { report_cap("  failed"); png_destroy_write_struct(&p, &i); return; }
   png_set_write_fn(p, NULL, cap_write, cap_flush);
   memset(&bkgd, 0, sizeof bkgd); memset(&sbit, 0, sizeof sbit); memset(&mod_time, 0, sizeof mod_time);
   memset(&uc, 0, sizeof uc); memset(profile, 0, sizeof profile);
   memset(entries, 0, sizeof entries); memset(&splt, 0, sizeof splt);
   memset(t, 0, sizeof t);
   if (variant == 0)
   {
      png_set_IHDR(p, i, w, 20, 8, PNG_COLOR_TYPE_PALETTE, 0, 0, 0);
      png_set_PLTE(p, i, pal, 4);
      png_set_tRNS(p, i, trans, 3, NULL);
      png_set_hIST(p, i, hist);
      bkgd.index = 2; png_set_bKGD(p, i, &bkgd);
      sbit.red = 8; sbit.green = 7; sbit.blue = 6; png_set_sBIT(p, i, &sbit);
      png_set_gAMA_fixed(p, i, 45455);
      png_set_cHRM_fixed(p, i, 31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000);
      png_set_sRGB(p, i, 0);
   }
   else
   {
      png_set_IHDR(p, i, w, 20, 8, PNG_COLOR_TYPE_RGB, 0, 0, 0);
      profile[3] = 132;
      png_set_iCCP(p, i, "an icc profile", 0, profile, 132);
      png_set_cICP(p, i, 12, 16, 0, 1);
      png_set_cLLI_fixed(p, i, 10000000, 4000000);
      png_set_mDCV_fixed(p, i, 34000, 16000, 13250, 34500, 7500, 3000, 15635, 16450, 10000000, 1);
   }
   png_set_pHYs(p, i, 2835, 2835, PNG_RESOLUTION_METER);
   png_set_oFFs(p, i, -10, 20, PNG_OFFSET_PIXEL);
   mod_time.year = 2026; mod_time.month = 11; mod_time.day = 10; mod_time.hour = 23; mod_time.minute = 59; mod_time.second = 58;
   png_set_tIME(p, i, &mod_time);
   png_set_pCAL(p, i, "bogus units", -1, 1, PNG_EQUATION_LINEAR, 2, "foo/bar", params);
   png_set_sCAL_s(p, i, PNG_SCALE_METER, "1.5", "2.25");
   png_set_eXIf_1(p, i, 12, exif);
   entries[0].red = 1; entries[0].green = 2; entries[0].blue = 3; entries[0].alpha = 4; entries[0].frequency = 5;
   entries[1].red = 255; entries[1].green = 254; entries[1].blue = 253; entries[1].alpha = 252; entries[1].frequency = 600;
   entries[2].red = 1000; entries[2].green = 2000; entries[2].blue = 3000; entries[2].alpha = 4000; entries[2].frequency = 5000;
   splt.name = (png_charp)"palette one"; splt.depth = (variant == 0) ? 8 : 16; splt.entries = entries; splt.nentries = 3;
   png_set_sPLT(p, i, &splt, 1);
   t[0].compression = PNG_TEXT_COMPRESSION_NONE; t[0].key = (png_charp)"Title"; t[0].text = (png_charp)"plain text"; t[0].text_length = 10;
   t[1].compression = PNG_TEXT_COMPRESSION_zTXt; t[1].key = (png_charp)"Comment"; t[1].text = (png_charp)"deflated text deflated text deflated text"; t[1].text_length = 41;
   t[2].compression = PNG_ITXT_COMPRESSION_zTXt; t[2].key = (png_charp)"Author"; t[2].lang = (png_charp)"en"; t[2].lang_key = (png_charp)"Autor";
   t[2].text = (png_charp)"international text international text"; t[2].text_length = 0;
   png_set_text(p, i, t, 3);
   uc.name[0] = 'v'; uc.name[1] = 'p'; uc.name[2] = 'A'; uc.name[3] = 'g'; uc.data = (png_byte *)"unknown"; uc.size = 7; uc.location = PNG_HAVE_PLTE;
   png_set_unknown_chunks(p, i, &uc, 1);
   png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_ALWAYS, (png_const_bytep)"vpAg", 1);
   png_write_info(p, i);
   for (y = 0; y < 20; y++)
   {
      int x;
      if (variant == 0) for (x = 0; x < w; x++) row[x] = (png_byte)((x + y) % 4);
      else fill_row(row, y, w);
      png_write_row(p, row);
   }
   png_write_end(p, i);
   report_cap("  wrote");
   png_destroy_write_struct(&p, &i);
}

static void write_config(void)
{
   int v, f;
   char label[80];
   static const int filters[] = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 0x10, 0x20, 0x40, 0x80, 0xf8, 0x28, 0x90, 0xfff, -1 };
   SECTION("write configuration");
   for (v = 0; v <= 28; v++) { snprintf(label, sizeof label, "compression variant %d", v); write_with(label, v); }
   for (v = 0; v <= 10; v++) { snprintf(label, sizeof label, "text compression variant %d", v); write_text_with(label, v); }
   for (v = 0; v <= 2; v++) { snprintf(label, sizeof label, "wide rows, variant %d", v); write_wide_with(label, v); }
   for (v = 0; v <= 1; v++) { snprintf(label, sizeof label, "every ancillary chunk, variant %d", v); write_chunks_with(label, v); }
   for (f = 0; f < (int)(sizeof filters / sizeof filters[0]); f++)
   {
      snprintf(label, sizeof label, "filter method 0 filters %#x before the start", filters[f]); write_filter_with(label, 0, filters[f], 0);
   }
   write_filter_with("filter method 1", 1, 8, 0);
   write_filter_with("filter method 64 without MNG", 64, 0x10, 0);
   write_filter_with("filter method 64 with MNG", 64, 0x10, 2);
   write_filter_with("filter UP after the start", 0, PNG_FILTER_UP, 1);
   write_filter_with("filter NONE after the start", 0, PNG_FILTER_NONE, 1);
   write_filter_with("filter ALL after the start", 0, PNG_ALL_FILTERS, 1);
   write_filter_when_started();
   {
      static const double w[] = { 1.0 }; static const png_fixed_point wf[] = { 100000 };
      png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_set_filter_heuristics(p, 1, 1, w, w);
      png_set_filter_heuristics_fixed(p, 1, 1, wf, wf);
      png_set_filter_heuristics(NULL, 0, 0, NULL, NULL);
      printf("heuristics: ignored\n");
      png_destroy_write_struct(&p, NULL);
   }
   write_flush_with("flush every row", 1, 0);
   write_flush_with("flush every 3 rows", 3, 0);
   write_flush_with("flush every 100 rows", 100, 0);
   write_flush_with("flush off", 0, 0);
   write_flush_with("flush negative", -5, 0);
   write_flush_with("manual flush", 0, 1);
   write_flush_with("manual flush and every 4", 4, 1);
   write_image_with("png_write_image", 0, 1);
   write_image_with("png_write_rows loop", 0, 0);
   write_image_with("png_write_image interlaced", 1, 1);
   write_image_with("png_write_row loop interlaced", 1, 0);
   write_adam7_pass_rows();
   write_palette_index_past();
   {
      png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      printf("buffer size: write %zu read %zu NULL %zu\n", png_get_compression_buffer_size(p),
         png_get_compression_buffer_size(r), png_get_compression_buffer_size(NULL));
      png_set_compression_buffer_size(r, 1234);
      png_set_compression_buffer_size(p, 1234);
      printf("after set: write %zu read %zu\n", png_get_compression_buffer_size(p), png_get_compression_buffer_size(r));
      if (setjmp(png_jmpbuf(r)) == 0) png_set_compression_buffer_size(r, 0);
      png_set_compression_buffer_size(NULL, 5);
      png_destroy_write_struct(&p, NULL);
      png_destroy_read_struct(&r, NULL, NULL);
   }
   write_chunks_by_hand();
}

/* ----------------------------------------------------------- read transforms */

static unsigned char img[1 << 14];
static size_t img_len, img_pos;

static void img_write(png_structp p, png_bytep d, size_t n)
{ (void)p; if (img_len + n <= sizeof img) memcpy(img + img_len, d, n); img_len += n; }
static void img_read(png_structp p, png_bytep d, size_t n)
{
   if (img_pos + n > img_len) png_error(p, "short read");
   memcpy(d, img + img_pos, n);
   img_pos += n;
}

static int with_chrm = 1, with_gama = 1, with_mdcv = 0, with_srgb = 0, with_cicp = 0, chrm_exact = 0, gama_value = 45455;
/* A palette's tRNS array ends at 200 (3 entries) in place of 255 (4). */
static int trns_short = 0;
static unsigned long long lcg_state = 88172645463325252ULL;
static unsigned lcg(void) { lcg_state = lcg_state * 6364136223846793005ULL + 1442695040888963407ULL; return (unsigned)(lcg_state >> 33); }

/* Write a 13 by 7 image of random samples into img. */
static int img_w = 13, img_h = 7;
static int make_image(int ct, int depth, int interlace, int trns)
{
   png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop wi = png_create_info_struct(w);
   png_byte rows[40][40 * 8];
   png_bytep ptrs[40];
   int y, x;
   img_len = 0;
   if (setjmp(png_jmpbuf(w))) { png_destroy_write_struct(&w, &wi); return 0; }
   png_set_write_fn(w, NULL, img_write, mem_flush);
   png_set_IHDR(w, wi, (png_uint_32)img_w, (png_uint_32)img_h, depth, ct, interlace ? PNG_INTERLACE_ADAM7 : 0, 0, 0);
   if (ct == PNG_COLOR_TYPE_PALETTE)
   {
      png_color pal[256]; int n = 1 << depth;
      for (x = 0; x < n; x++) { pal[x].red = (png_byte)(x * 37); pal[x].green = (png_byte)(x * 11 + 5); pal[x].blue = (png_byte)(255 - x * 3); }
      png_set_PLTE(w, wi, pal, n);
      if (trns) { png_byte a[4] = { 0, 128, 200, 255 }; int m = trns_short ? 3 : 4; png_set_tRNS(w, wi, a, n < m ? n : m, NULL); }
   }
   else if (trns && ct == PNG_COLOR_TYPE_GRAY)
   { png_color_16 t; memset(&t, 0, sizeof t); t.gray = (png_uint_16)(depth == 16 ? 0x1234 : 1 % (1 << depth)); png_set_tRNS(w, wi, NULL, 0, &t); }
   else if (trns && ct == PNG_COLOR_TYPE_RGB)
   { png_color_16 t; memset(&t, 0, sizeof t); t.red = 1; t.green = 2; t.blue = (png_uint_16)(depth == 16 ? 0x0303 : 3); png_set_tRNS(w, wi, NULL, 0, &t); }
   for (y = 0; y < img_h; y++)
   {
      for (x = 0; x < img_w * 8; x++) rows[y][x] = (png_byte)lcg();
      if (ct == PNG_COLOR_TYPE_PALETTE && depth < 8)
         for (x = 0; x < img_w; x++) { /* indices below the palette size, any packing */ }
      ptrs[y] = rows[y];
   }
   if (trns && ct == PNG_COLOR_TYPE_GRAY && depth <= 8) for (y = 0; y < img_h; y++) rows[y][0] = (png_byte)(rows[y][0] & 0x3f);
   if (ct == PNG_COLOR_TYPE_PALETTE && depth == 8) for (y = 0; y < img_h; y++) for (x = 0; x < img_w; x += 2) rows[y][x] = (png_byte)(rows[y][x] & 3);
   if (ct == PNG_COLOR_TYPE_RGB || ct == PNG_COLOR_TYPE_RGB_ALPHA)
   {
      int bytes = depth / 8, ch = ct == PNG_COLOR_TYPE_RGB ? 3 : 4, b;
      for (y = 0; y < img_h; y++) for (x = 0; x < img_w; x += 3) for (b = 0; b < bytes; b++) rows[y][(x * ch + 1) * bytes + b] = rows[y][(x * ch + 2) * bytes + b] = rows[y][(x * ch) * bytes + b];
   }
   { png_color_8 sb; memset(&sb, 0, sizeof sb); sb.red = sb.green = sb.blue = sb.gray = sb.alpha = (png_byte)(depth > 1 ? depth - 1 : 1); png_set_sBIT(w, wi, &sb); }
   if (with_gama) png_set_gAMA_fixed(w, wi, gama_value);
   if (with_mdcv) png_set_mDCV_fixed(w, wi, 31270, 32900, 68000, 32000, 26500, 69000, 15000, 6000, 10000000, 50);
   if (with_chrm && chrm_exact) png_set_cHRM_fixed(w, wi, 31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000);
   else if (with_chrm) png_set_cHRM_fixed(w, wi, 31270, 32900, 70800, 29200, 17000, 79700, 13100, 4600);
   if (with_srgb) png_set_sRGB(w, wi, 0);
   if (with_cicp) png_set_cICP(w, wi, 1, 13, 0, 1);
   { png_color_16 bk; memset(&bk, 0, sizeof bk); bk.index = 1; bk.gray = (png_uint_16)(depth == 16 ? 0x7878 : 1 % (1 << depth)); bk.red = (png_uint_16)(depth == 16 ? 0x6464 : 100); bk.green = (png_uint_16)(depth == 16 ? 0x9696 : 150); bk.blue = (png_uint_16)(depth == 16 ? 0xc8c8 : 200); png_set_bKGD(w, wi, &bk); }
   png_write_info(w, wi);
   if (interlace) png_set_interlace_handling(w);
   {
      int passes = interlace ? 7 : 1, pass;
      for (pass = 0; pass < passes; pass++) for (y = 0; y < img_h; y++) png_write_row(w, ptrs[y]);
   }
   png_write_end(w, wi);
   png_destroy_write_struct(&w, &wi);
   return 1;
}

static int user_calls;
static png_uint_32 user_new_rowbytes;
static size_t user_info_rowbytes;
static void user_fn(png_structp p, png_row_infop ri, png_bytep data)
{
   png_uint_32 i;
   (void)p;
   if (user_calls++ == 0)
      printf("  user transform row_info: w %u rowbytes %zu ct %u depth %u channels %u pixel_depth %u\n", ri->width,
         (size_t)ri->rowbytes, ri->color_type, ri->bit_depth, ri->channels, ri->pixel_depth);
   /* Only as much as png_read_update_info said a row holds. */
   for (i = 0; i < user_new_rowbytes && i < user_info_rowbytes; i++) data[i] = (png_byte)(i * 7 + (png_byte)user_calls);
}

static png_byte late_alpha[256];
static int late_nt;
static void read_config(const char *label, int ct, int depth, int interlace, int trns, int config)
{
   png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop ri = png_create_info_struct(r);
   /* buf is volatile: it changes after the setjmp below, whose error path
    * frees it (C11 7.13.2.1). */
   png_bytep rows[7]; unsigned char *volatile buf = NULL; size_t rb = 0; int y, passes = 1;
   unsigned long long h = 14695981039346656037ULL;
   png_color_8 sh;
   png_color_16 bgc;
   png_color qpal[256];
   unsigned short qhist[256];
   img_pos = 0; user_calls = 0;
   printf("%s config %d\n", label, config);
   if (setjmp(png_jmpbuf(r))) { printf("  failed\n"); png_destroy_read_struct(&r, &ri, NULL); free(buf); return; }
   png_set_read_fn(r, NULL, img_read);
   png_read_info(r, ri);
   (void)trns; (void)depth; (void)ct;
   { int q; memset(qpal, 0, sizeof qpal); memset(qhist, 0, sizeof qhist);
     for (q = 0; q < 32; q++) { qpal[q].red = (png_byte)(q * 37); qpal[q].green = (png_byte)(q * 91 + 11); qpal[q].blue = (png_byte)(q * 53 + 5); qhist[q] = (unsigned short)((q * 7919 + 13) % 1000); } }
   memset(&bgc, 0, sizeof bgc); bgc.index = 2; bgc.gray = (png_uint_16)(depth == 16 ? 0x7878 : depth == 8 ? 120 : 1 % (1 << depth));
   bgc.red = (png_uint_16)(depth == 16 ? 0x6464 : 100); bgc.green = (png_uint_16)(depth == 16 ? 0x9696 : 150); bgc.blue = (png_uint_16)(depth == 16 ? 0xc8c8 : 200);
   /* The sBIT written above is depth - 1; a shift of another value tells the two sources apart (a palette is shifted by the sBIT). */
   memset(&sh, 0, sizeof sh); sh.red = sh.green = sh.blue = sh.gray = sh.alpha = (png_byte)(depth > 2 ? depth - 2 : 1);
   switch (config)
   {
      case 1: png_set_expand(r); break;
      case 2: png_set_expand_16(r); break;
      case 3: png_set_palette_to_rgb(r); break;
      case 4: png_set_tRNS_to_alpha(r); break;
      case 5: png_set_expand_gray_1_2_4_to_8(r); break;
      case 6: png_set_gray_to_rgb(r); break;
      case 7: png_set_scale_16(r); break;
      case 8: png_set_strip_16(r); break;
      case 9: png_set_strip_alpha(r); break;
      case 10: png_set_packing(r); break;
      case 11: png_set_packswap(r); break;
      case 12: png_set_swap(r); break;
      case 13: png_set_shift(r, &sh); break;
      case 14: png_set_bgr(r); break;
      case 15: png_set_invert_alpha(r); break;
      case 16: png_set_invert_mono(r); break;
      case 17: png_set_swap_alpha(r); break;
      case 18: png_set_expand(r); png_set_gray_to_rgb(r); png_set_strip_alpha(r); break;
      case 19: png_set_expand_16(r); png_set_bgr(r); png_set_swap_alpha(r); break;
      case 20: png_set_packing(r); png_set_invert_mono(r); png_set_packswap(r); break;
      case 21: png_set_scale_16(r); png_set_tRNS_to_alpha(r); png_set_gray_to_rgb(r); png_set_invert_alpha(r); break;
      case 22: png_set_strip_16(r); png_set_swap(r); png_set_bgr(r); break;
      case 23: png_set_expand(r); png_set_shift(r, &sh); break;
      case 24: png_set_expand(r); png_set_expand(r); png_set_expand_16(r); break;
      case 25: { png_color_8 bad; memset(&bad, 0, sizeof bad); png_set_shift(r, &bad); png_set_shift(r, NULL); } break;
      case 26: png_set_read_user_transform_fn(r, user_fn); png_set_user_transform_info(r, r, 0, 0); break;
      case 27: png_set_read_user_transform_fn(r, user_fn); png_set_user_transform_info(r, r, 16, 4); break;
      case 28: png_set_read_user_transform_fn(r, user_fn); png_set_user_transform_info(r, NULL, 0, 2); break;
      case 29: png_set_filler(r, 0xa5, PNG_FILLER_AFTER); break;
      case 30: png_set_filler(r, 0xa5, PNG_FILLER_BEFORE); break;
      case 31: png_set_filler(r, 0x1234, PNG_FILLER_AFTER); break;
      case 32: png_set_filler(r, 0xbeef, PNG_FILLER_BEFORE); break;
      case 33: png_set_add_alpha(r, 0xff, PNG_FILLER_AFTER); break;
      case 34: png_set_add_alpha(r, 0x77, PNG_FILLER_BEFORE); break;
      case 35: png_set_expand(r); png_set_gray_to_rgb(r); png_set_filler(r, 0x3c, PNG_FILLER_AFTER); break;
      case 36: png_set_expand(r); png_set_filler(r, 0x3c, PNG_FILLER_BEFORE); break;
      case 37: png_set_strip_alpha(r); png_set_add_alpha(r, 0x80, PNG_FILLER_AFTER); break;
      case 38: png_set_expand_16(r); png_set_add_alpha(r, 0x1234, PNG_FILLER_BEFORE); png_set_swap_alpha(r); break;
      case 39: png_set_scale_16(r); png_set_filler(r, 0x42, PNG_FILLER_AFTER); png_set_bgr(r); break;
      case 40: png_set_gray_to_rgb(r); png_set_add_alpha(r, 0xffff, PNG_FILLER_AFTER); png_set_swap(r); break;
      case 41: png_set_filler(r, 0x11, PNG_FILLER_AFTER); png_set_filler(r, 0x22, PNG_FILLER_BEFORE); break;
      case 42: png_set_add_alpha(r, 0x55, PNG_FILLER_AFTER); png_set_invert_alpha(r); break;
      case 43: png_set_filler(r, 0x12345678u, 7); break;
      case 44: png_set_gamma_fixed(r, 220000, 100000); break;
      case 45: png_set_gamma_fixed(r, 100000, 45455); break;
      case 46: png_set_gamma_fixed(r, 150000, 70000); break;
      case 47: png_set_gamma_fixed(r, 220000, 100000); png_set_expand(r); break;
      case 48: png_set_gamma_fixed(r, 220000, 100000); png_set_gray_to_rgb(r); break;
      case 49: png_set_gamma_fixed(r, 220000, 100000); png_set_scale_16(r); break;
      case 50: png_set_gamma_fixed(r, 220000, 100000); png_set_strip_16(r); break;
      case 51: png_set_gamma_fixed(r, 220000, 100000); png_set_expand_16(r); break;
      case 52: png_set_gamma_fixed(r, 220000, 100000); png_set_packing(r); break;
      case 53: png_set_gamma(r, 2.2, 0.8); break;
      case 54: png_set_gamma_fixed(r, 0, 50000); break;
      case 55: png_set_gamma_fixed(r, -1, -1); break;
      case 56: png_set_gamma_fixed(r, 50, 100000); break;
      case 57: png_set_gamma_fixed(r, 220000, 100000); png_set_add_alpha(r, 0xff, PNG_FILLER_AFTER); png_set_bgr(r); break;
      case 58: png_set_gamma_fixed(r, 100000, 220000); png_set_expand(r); png_set_scale_16(r); break;
      case 59: png_set_gamma_fixed(r, 220000, 100000); png_set_gamma_fixed(r, 100000, 45455); break;
      case 60: png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0.0); break;
      case 61: png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_FILE, 0, 0.0); break;
      case 62: png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_UNIQUE, 0, 2.2); break;
      case 63: png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 1, 0.0); png_set_expand(r); break;
      case 64: png_set_gamma_fixed(r, 220000, 100000); png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0.0); break;
      case 65: png_set_gamma_fixed(r, 220000, 100000); png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_FILE, 0, 0.0); break;
      case 66: png_set_gamma_fixed(r, 220000, 100000); png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_UNIQUE, 1, 1.0); png_set_expand_16(r); break;
      case 67: png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0.0); png_set_gray_to_rgb(r); break;
      case 68: png_set_gamma_fixed(r, 220000, 100000); png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0.0); png_set_scale_16(r); break;
      case 69: png_set_gamma_fixed(r, 150000, 100000); png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_UNIQUE, 0, 1.5); png_set_strip_16(r); break;
      case 70: bgc.red = bgc.green = bgc.blue = bgc.gray; png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0.0); png_set_gray_to_rgb(r); break;
      case 71: bgc.red = bgc.green = bgc.blue = bgc.gray; png_set_gamma_fixed(r, 220000, 100000); png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 1, 0.0); png_set_expand(r); png_set_gray_to_rgb(r); break;
      case 72: png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_UNKNOWN, 0, 0.0); break;
      case 73: png_set_background(r, NULL, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0.0); break;
      case 74: png_set_alpha_mode(r, PNG_ALPHA_PNG, 2.2); break;
      case 75: png_set_alpha_mode(r, PNG_ALPHA_ASSOCIATED, 2.2); break;
      case 76: png_set_alpha_mode(r, PNG_ALPHA_OPTIMIZED, PNG_DEFAULT_sRGB); break;
      case 77: png_set_alpha_mode(r, PNG_ALPHA_BROKEN, 2.2); break;
      case 78: png_set_alpha_mode(r, 9, 2.2); break;
      case 79: png_set_alpha_mode(r, PNG_ALPHA_ASSOCIATED, 1.0); break;
      case 80: png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0.0); png_set_alpha_mode(r, PNG_ALPHA_ASSOCIATED, 2.2); break;
      case 81: png_set_alpha_mode(r, PNG_ALPHA_PNG, 2.2); png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0.0); break;
      case 82: png_set_alpha_mode_fixed(r, PNG_ALPHA_ASSOCIATED, 220000); png_set_expand(r); break;
      case 83: png_set_alpha_mode(r, PNG_ALPHA_OPTIMIZED, 2.2); png_set_expand_16(r); break;
      case 84: png_set_alpha_mode(r, PNG_ALPHA_BROKEN, 2.2); png_set_scale_16(r); break;
      case 85: png_set_alpha_mode(r, PNG_ALPHA_ASSOCIATED, 2.2); png_set_gray_to_rgb(r); png_set_gamma_fixed(r, 220000, 100000); break;
      case 87: png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0.0); png_set_expand_16(r); break;
      case 88: png_set_gamma_fixed(r, 220000, 100000); png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_FILE, 0, 0.0); png_set_expand(r); png_set_expand_16(r); break;
      case 89: png_set_rgb_to_gray(r, 1, -1.0, -1.0); break;
      case 90: png_set_rgb_to_gray(r, 2, -1.0, -1.0); break;
      case 91: png_set_rgb_to_gray(r, 3, -1.0, -1.0); break;
      case 92: png_set_rgb_to_gray_fixed(r, 1, 21260, 71520); break;
      case 93: png_set_rgb_to_gray(r, 1, 0.3, 0.5); break;
      case 94: png_set_rgb_to_gray_fixed(r, 1, 80000, 50000); break;
      case 95: png_set_rgb_to_gray(r, 9, -1.0, -1.0); break;
      case 96: png_set_gamma_fixed(r, 220000, 100000); png_set_rgb_to_gray(r, 1, -1.0, -1.0); break;
      case 97: png_set_gamma_fixed(r, 100000, 45455); png_set_rgb_to_gray_fixed(r, 2, 30000, 59000); break;
      case 98: png_set_gamma_fixed(r, 220000, 100000); png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0.0); png_set_rgb_to_gray(r, 1, -1.0, -1.0); break;
      case 99: png_set_rgb_to_gray(r, 1, -1.0, -1.0); png_set_expand_16(r); png_set_strip_alpha(r); break;
      case 100: png_set_gamma_fixed(r, 220000, 100000); png_set_rgb_to_gray(r, 1, -1.0, -1.0); png_set_scale_16(r); break;
      case 101: png_set_alpha_mode(r, PNG_ALPHA_ASSOCIATED, 2.2); png_set_rgb_to_gray(r, 1, -1.0, -1.0); break;
      case 102: png_set_rgb_to_gray(r, 2, -1.0, -1.0); png_set_expand(r); break;
      case 103: png_set_rgb_to_gray_fixed(r, 1, 0, 0); break;
      case 104: png_set_rgb_to_gray_fixed(r, 1, 100000, 0); break;
      case 105: png_set_gamma_fixed(r, 150000, 100000); png_set_rgb_to_gray_fixed(r, 1, 10000, 70000); png_set_gray_to_rgb(r); break;
      case 106: png_set_quantize(r, qpal, 16, 8, NULL, 1); break;
      case 107: png_set_quantize(r, qpal, 16, 8, qhist, 1); break;
      case 108: png_set_quantize(r, qpal, 8, 4, qhist, 0); break;
      case 109: png_set_quantize(r, qpal, 12, 5, NULL, 0); break;
      case 110: png_set_quantize(r, qpal, 12, 5, NULL, 1); break;
      case 111: png_set_quantize(r, qpal, 6, 8, NULL, 1); break;
      case 112: png_set_expand(r); png_set_quantize(r, qpal, 20, 10, qhist, 1); break;
      case 113: png_set_gamma_fixed(r, 220000, 100000); png_set_quantize(r, qpal, 30, 7, NULL, 1); break;
      case 114: png_set_quantize(r, NULL, 16, 8, NULL, 1); break;
      case 115: png_set_quantize(r, qpal, 16, 8, NULL, 0); png_set_quantize(r, qpal, 16, 4, qhist, 1); break;
      case 116: png_set_quantize(r, qpal, 32, 32, NULL, 1); break;
      case 117: png_set_quantize(r, qpal, 32, 3, qhist, 1); png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0.0); break;
      case 118: png_set_quantize(r, qpal, 32, 1, NULL, 0); break;
      case 120: { png_color tie[3]; unsigned short th[3] = { 50, 40, 1 }; memset(tie, 0, sizeof tie); tie[1].red = 20; tie[2].red = 10; png_set_quantize(r, tie, 3, 2, th, 0); } break;
      /* png_init_read_transformations inverts a palette's tRNS alphas for
         a background to expand with inverted alpha, then composes them
         (#673's alpha table is rebuilt after it). */
      case 129: png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 1, 0.0); png_set_expand_gray_1_2_4_to_8(r); png_set_invert_alpha(r); break;
      /* New tRNS alphas set after png_read_update_info, below: the rows'
         expansion reads them (#673's alpha table follows png_set_tRNS).
         They are taken here: the update's expansion clears the info's
         tRNS. */
      case 130:
      {
         png_bytep ta = NULL; int nt = 0, q;
         late_nt = 0;
         if (png_get_tRNS(r, ri, &ta, &nt, NULL) && ta && nt > 0)
         {
            for (q = 0; q < nt; q++) late_alpha[q] = (png_byte)(255 - ta[q] / 2);
            late_nt = nt;
         }
         png_set_expand(r);
      }
      break;
      case 121: png_set_background_fixed(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0); break;
      case 122: png_set_background_fixed(r, &bgc, PNG_BACKGROUND_GAMMA_FILE, 0, 0); break;
      case 123: png_set_background_fixed(r, &bgc, PNG_BACKGROUND_GAMMA_UNIQUE, 0, 220000); break;
      case 124: png_set_gamma_fixed(r, 220000, 100000); png_set_background_fixed(r, &bgc, PNG_BACKGROUND_GAMMA_UNIQUE, 1, 100000); png_set_expand_16(r); break;
      case 125: png_set_gamma_fixed(r, 220000, 100000); png_set_background_fixed(r, &bgc, PNG_BACKGROUND_GAMMA_SCREEN, 1, 0); png_set_expand(r); break;
      case 126: png_set_background_fixed(r, NULL, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0); break;
      /* A significant file gamma (0.94) with a screen gamma (1.04) that is
         not, whose product (0.9776) is not either: no PNG_GAMMA, so the
         compose alone asks for the gamma tables. */
      case 127: png_set_gamma_fixed(r, 104000, 94000); png_set_background(r, &bgc, PNG_BACKGROUND_GAMMA_FILE, 0, 0.0); break;
      case 119: png_set_quantize(r, qpal, 0, 0, NULL, 1); break;
      case 86: png_set_alpha_mode(r, PNG_ALPHA_OPTIMIZED, 2.2); png_set_strip_16(r); png_set_expand(r); break;
      /* Config 27's depth and channels outside a byte: png_set_user_transform_info
         keeps each one's low byte (upstream's (png_byte) casts), so 16 and 4. */
      case 128: png_set_read_user_transform_fn(r, user_fn); png_set_user_transform_info(r, r, 16 + 256, 4 - 256); break;
      /* A user transform that names only its depth (131) or only its
         channels (132): the row keeps the other, and a pixel deeper than
         the buffers were sized for is upstream's "sequential row
         overflow" (#757, RT5's spec_user_fits). */
      case 131: png_set_read_user_transform_fn(r, user_fn); png_set_user_transform_info(r, r, 16, 0); break;
      case 132: png_set_read_user_transform_fn(r, user_fn); png_set_user_transform_info(r, r, 0, 4); break;
   }
   if ((config >= 26 && config <= 28) || config == 128 || config == 131 || config == 132)
   {
      png_uint_32 w = png_get_image_width(r, ri);
      int big = config == 27 || config == 128;
      int ud = big || config == 131 ? 16 : 0, uc = big || config == 132 ? 4 : config == 28 ? 2 : 0;
      int d0 = png_get_bit_depth(r, ri), c0 = png_get_channels(r, ri);
      user_new_rowbytes = (png_uint_32)(((ud ? ud : d0) * (uc ? uc : c0) * w + 7) / 8);
      /* A one-sided user transform declares a row wider than depth *
         channels (#759): the callback writes nothing, and the read meets
         the depth check after it. */
      if (config == 131 || config == 132) user_new_rowbytes = 0;
      printf("  user transform pointer: %s\n", png_get_user_transform_ptr(r) == (config == 28 ? NULL : (void *)r) ? "as set" : "different");
   }
   if (interlace) passes = png_set_interlace_handling(r);
   png_read_update_info(r, ri);
   printf("  info: ct %u depth %u channels %u rowbytes %zu passes %d valid %x\n", png_get_color_type(r, ri), png_get_bit_depth(r, ri),
      png_get_channels(r, ri), png_get_rowbytes(r, ri), passes, png_get_valid(r, ri, 0xffffffffu));
   { png_fixed_point g = 0; png_color_16p bk = NULL;
     printf("  after update: gAMA %s %d bKGD %s", png_get_gAMA_fixed(r, ri, &g) ? "yes" : "no", g, png_get_bKGD(r, ri, &bk) ? "yes" : "no");
     if (bk) printf(" index %u r %u g %u b %u gray %u", bk->index, bk->red, bk->green, bk->blue, bk->gray);
     printf("\n"); }
   if (config == 0) { if (setjmp(png_jmpbuf(r)) == 0) { png_set_expand(r); printf("  late set_expand: accepted\n"); } else printf("  late set_expand: refused\n"); }
   if (config == 130 && late_nt > 0)
   {
      png_set_tRNS(r, ri, late_alpha, late_nt, NULL);
      printf("  late set_tRNS: %d alphas\n", late_nt);
   }
   rb = png_get_rowbytes(r, ri);
   user_info_rowbytes = rb;
   buf = (unsigned char *)calloc(7, rb + 16);
   for (y = 0; y < 7; y++) rows[y] = buf + y * (rb + 16);
   printf("  current row %u pass %u before\n", png_get_current_row_number(r), png_get_current_pass_number(r));
   png_read_image(r, rows);
   printf("  current row %u pass %u after\n", png_get_current_row_number(r), png_get_current_pass_number(r));
   for (y = 0; y < 7; y++) { size_t i; for (i = 0; i < rb; i++) { h ^= rows[y][i]; h *= 1099511628211ULL; } }
   if (config >= 106 && config <= 120)
   {
      png_colorp pl = NULL; int np = 0, got = png_get_PLTE(r, ri, &pl, &np);
      printf("  quantize palette %016llx; PLTE %d n %d", fnv64((const unsigned char *)qpal, sizeof qpal), got, np);
      if (got && pl) printf(" %016llx", fnv64((const unsigned char *)pl, (size_t)np * 3));
      printf("\n");
   }
   printf("  rows %016llx user calls %d rgb_to_gray status %d\n", h, user_calls, png_get_rgb_to_gray_status(r));
   png_read_end(r, ri);
   png_destroy_read_struct(&r, &ri, NULL);
   free(buf);
}

static void read_transforms(void)
{
   static const struct { int ct, depth; } kinds[] = {
      { 0, 1 }, { 0, 2 }, { 0, 4 }, { 0, 8 }, { 0, 16 }, { 2, 8 }, { 2, 16 }, { 3, 1 }, { 3, 2 }, { 3, 4 }, { 3, 8 },
      { 4, 8 }, { 4, 16 }, { 6, 8 }, { 6, 16 }
   };
   unsigned k; int trns, il, config;
   char label[64];
   SECTION("read transforms");
   for (k = 0; k < sizeof kinds / sizeof kinds[0]; k++)
      for (trns = 0; trns < 2; trns++)
         for (il = 0; il < 2; il++)
         {
            if (trns && (kinds[k].ct == 4 || kinds[k].ct == 6)) continue;
            if (!make_image(kinds[k].ct, kinds[k].depth, il, trns)) { printf("could not make ct %d depth %d\n", kinds[k].ct, kinds[k].depth); continue; }
            snprintf(label, sizeof label, "ct %d depth %d%s%s", kinds[k].ct, kinds[k].depth, il ? " interlaced" : "", trns ? " tRNS" : "");
            for (config = 0; config <= 132; config++)
            {
               if (((config >= 24 && config <= 28) || config == 128 || config == 131 || config == 132) && (il || trns)) continue;
               read_config(label, kinds[k].ct, kinds[k].depth, il, trns, config);
            }
         }
   with_chrm = 0; with_gama = 0;
   for (k = 0; k < sizeof kinds / sizeof kinds[0]; k++)
   {
      if (kinds[k].ct != 2 && kinds[k].ct != 6 && kinds[k].ct != 3) continue;
      if (kinds[k].depth != 8 && kinds[k].depth != 16) continue;
      if (!make_image(kinds[k].ct, kinds[k].depth, 0, 0)) continue;
      snprintf(label, sizeof label, "no cHRM or gAMA ct %d depth %d", kinds[k].ct, kinds[k].depth);
      for (config = 89; config <= 120; config++) read_config(label, kinds[k].ct, kinds[k].depth, 0, 0, config);
   }
   /* mDCV's primaries come ahead of cHRM's: both present, only mDCV's differ from the defaults. */
   with_chrm = 1; with_gama = 0; with_mdcv = 1;
   for (k = 0; k < sizeof kinds / sizeof kinds[0]; k++)
   {
      if (kinds[k].ct != 2 && kinds[k].ct != 6) continue;
      if (kinds[k].depth != 8 && kinds[k].depth != 16) continue;
      if (!make_image(kinds[k].ct, kinds[k].depth, 0, 0)) continue;
      snprintf(label, sizeof label, "mDCV and cHRM ct %d depth %d", kinds[k].ct, kinds[k].depth);
      for (config = 89; config <= 93; config++) read_config(label, kinds[k].ct, kinds[k].depth, 0, 0, config);
   }
   with_mdcv = 0;
   with_chrm = 1; with_gama = 1;
   {
      png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      printf("NULL: ");
      png_set_expand(NULL); png_set_gray_to_rgb(NULL); png_set_packing(NULL); png_set_swap(NULL); png_set_bgr(NULL);
      png_set_shift(NULL, NULL); png_set_strip_16(NULL); png_set_user_transform_info(NULL, NULL, 1, 1);
      png_set_filler(NULL, 1, 1); png_set_add_alpha(NULL, 1, 0);
      png_set_rgb_to_gray(NULL, 1, 0.5, 0.5); printf("status %d ", png_get_rgb_to_gray_status(NULL));
      printf("rowno %u pass %u ptr %s\n", png_get_current_row_number(NULL), png_get_current_pass_number(NULL),
         png_get_user_transform_ptr(NULL) ? "set" : "NULL");
      png_read_image(NULL, NULL);
      printf("fresh read struct: row %u pass %u\n", png_get_current_row_number(r), png_get_current_pass_number(r));
      png_destroy_read_struct(&r, NULL, NULL);
   }
}

/* ------------------------------------------------------- filler on write */

static void write_filler_case(int ct, int depth, int loc, int add_alpha, int before_ihdr)
{
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   png_byte row[24 * 8];
   int y, x, ch = ct == 2 ? 4 : ct == 0 ? 2 : 1;
   cap_len = 0; flush_calls = 0;
   printf("write filler ct %d depth %d loc %d%s%s\n", ct, depth, loc, add_alpha ? " add_alpha" : "", before_ihdr ? " before IHDR" : "");
   if (setjmp(png_jmpbuf(p))) { report_cap("  failed"); png_destroy_write_struct(&p, &i); return; }
   png_set_write_fn(p, NULL, cap_write, cap_flush);
   if (before_ihdr) { if (add_alpha) png_set_add_alpha(p, 0xff, loc); else png_set_filler(p, 0xff, loc); }
   png_set_IHDR(p, i, 24, 20, depth, ct, 0, 0, 0);
   if (!before_ihdr) { if (add_alpha) png_set_add_alpha(p, 0xff, loc); else png_set_filler(p, 0xff, loc); }
   png_write_info(p, i);
   for (y = 0; y < 20; y++)
   {
      for (x = 0; x < 24 * 8; x++) row[x] = (png_byte)(x * 7 + y * 13);
      (void)ch;
      png_write_row(p, row);
   }
   png_write_end(p, i);
   report_cap("  wrote");
   png_destroy_write_struct(&p, &i);
}

static void filler_write(void)
{
   static const struct { int ct, depth; } kinds[] = {
      { 0, 1 }, { 0, 4 }, { 0, 8 }, { 0, 16 }, { 2, 8 }, { 2, 16 }, { 3, 8 }, { 4, 8 }, { 6, 8 }
   };
   unsigned k; int loc, add;
   SECTION("write filler");
   for (k = 0; k < sizeof kinds / sizeof kinds[0]; k++)
      for (loc = 0; loc < 2; loc++)
         for (add = 0; add < 2; add++)
            write_filler_case(kinds[k].ct, kinds[k].depth, loc, add, 0);
   write_filler_case(2, 8, 1, 0, 1);
   write_filler_case(0, 8, 0, 1, 1);
}

/* png_write_info inverts a palette image's tRNS alpha, in the info, when
   png_set_invert_alpha is set: after PLTE and its "Valid palette required"
   check, so a missing PLTE leaves the alpha as it was. */
static void invert_alpha_trns_case(int with_plte)
{
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   png_color pal[4] = { { 1, 2, 3 }, { 4, 5, 6 }, { 7, 8, 9 }, { 10, 11, 12 } };
   png_byte alpha[3] = { 10, 200, 255 };
   png_bytep got = NULL;
   int n = 0;
   cap_len = 0; flush_calls = 0;
   printf("invert alpha tRNS%s\n", with_plte ? " with PLTE" : " without PLTE");
   if (setjmp(png_jmpbuf(p)))
   {
      png_get_tRNS(p, i, &got, &n, NULL);
      printf("  failed, tRNS %d: %u %u %u\n", n, got ? got[0] : 0, got ? got[1] : 0, got ? got[2] : 0);
      png_destroy_write_struct(&p, &i);
      return;
   }
   png_set_write_fn(p, NULL, cap_write, cap_flush);
   png_set_IHDR(p, i, 4, 3, 8, PNG_COLOR_TYPE_PALETTE, 0, 0, 0);
   if (with_plte) png_set_PLTE(p, i, pal, 4);
   png_set_tRNS(p, i, alpha, 3, NULL);
   png_set_invert_alpha(p);
   png_write_info(p, i);
   png_get_tRNS(p, i, &got, &n, NULL);
   printf("  wrote, tRNS %d: %u %u %u\n", n, got[0], got[1], got[2]);
   report_cap("  stream");
   png_destroy_write_struct(&p, &i);
}

/* Where png_init_read_transformations takes the RGB to gray coefficients
   from: the image's primaries when an mDCV chunk was read, never when an
   sRGB chunk was (and no mDCV), else when a cHRM chunk was. Each chunk
   combination is read with png_set_rgb_to_gray's default coefficients;
   the primaries differ from sRGB's, so the source shows in the rows. */
static void rgb_to_gray_sources(void)
{
   int saved[5] = { with_chrm, with_gama, with_mdcv, with_srgb, chrm_exact };
   int combo;
   for (combo = 0; combo < 8; combo++)
   {
      char label[64];
      with_mdcv = combo & 1; with_srgb = (combo >> 1) & 1; with_chrm = (combo >> 2) & 1;
      with_gama = 0; chrm_exact = 0;
      if (!make_image(PNG_COLOR_TYPE_RGB, 8, 0, 0)) { printf("rgb to gray source %d: could not make\n", combo); continue; }
      snprintf(label, sizeof label, "rgb to gray mDCV %d sRGB %d cHRM %d", with_mdcv, with_srgb, with_chrm);
      read_config(label, PNG_COLOR_TYPE_RGB, 8, 0, 0, 89);
   }
   with_chrm = saved[0]; with_gama = saved[1]; with_mdcv = saved[2]; with_srgb = saved[3]; chrm_exact = saved[4];
}

/* ------------------------------------------------------- progressive reader */

static int pr_cfg, pr_events, pr_ended, pr_full;
static size_t pr_rowbytes;
static unsigned long long pr_hash;
static unsigned char pr_disp[40 * 300];
static png_structp pr_png;

static void pr_mix(const void *p, size_t n) { const unsigned char *b = (const unsigned char *)p; while (n--) { pr_hash ^= *b++; pr_hash *= 1099511628211ULL; } }

static void pr_info_cb(png_structp p, png_infop i)
{
   png_color_16 bg;
   memset(&bg, 0, sizeof bg); bg.red = 100; bg.green = 150; bg.blue = 200; bg.gray = 120;
   switch (pr_cfg)
   {
      case 1: png_set_interlace_handling(p); break;
      case 2: png_set_expand(p); png_set_interlace_handling(p); break;
      case 3: png_set_gray_to_rgb(p); png_set_bgr(p); break;
      case 4: png_set_gamma_fixed(p, 220000, 100000); png_set_scale_16(p); break;
      case 5: png_set_background(p, &bg, PNG_BACKGROUND_GAMMA_SCREEN, 0, 0.0); png_set_interlace_handling(p); break;
      case 6: png_set_filler(p, 0x77, PNG_FILLER_AFTER); png_set_swap_alpha(p); break;
      case 8: png_set_interlace_handling(p); break;
      case 9: png_set_expand_16(p); png_set_packswap(p); png_set_invert_mono(p); break;
      case 10: png_set_packing(p); png_set_interlace_handling(p); break;
   }
   png_read_update_info(p, i);
   pr_rowbytes = png_get_rowbytes(p, i);
   /* Only a row of the full width has its bytes defined: the rest of an
      interlaced pass's row is what the buffer held before. */
   pr_full = png_get_interlace_type(p, i) == 0 || pr_cfg == 1 || pr_cfg == 2 || pr_cfg == 5 || pr_cfg == 8 || pr_cfg == 10;
   /* An interlaced image under 8 pixels wide has passes whose expansion reads
      pixels the pass lacks, so those bytes are not defined either: only the
      sequence of rows and passes is compared there. */
   if (png_get_interlace_type(p, i) != 0 && png_get_image_width(p, i) < 8) pr_full = 0;
   printf("  info: %ux%u ct %u depth %u rowbytes %zu interlace %u\n", png_get_image_width(p, i), png_get_image_height(p, i),
      png_get_color_type(p, i), png_get_bit_depth(p, i), pr_rowbytes, png_get_interlace_type(p, i));
}

static void pr_row_cb(png_structp p, png_bytep row, png_uint_32 n, int pass)
{
   pr_events++;
   pr_mix(&n, sizeof n); pr_mix(&pass, sizeof pass);
   /* Without interlace handling the application gets each pass's row, whose
      unused tail is uninitialised memory in libpng, so only these are used. */
   if (row && pr_full) { pr_mix(row, pr_rowbytes); if (n < 40) png_progressive_combine_row(p, pr_disp + n * 300, row); }
   else pr_mix("N", 1);
}

static void pr_end_cb(png_structp p, png_infop i) { (void)p; (void)i; pr_ended = 1; }

static void progressive_run(const char *label, int cfg, size_t step, size_t cut)
{
   png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   size_t pos = 0, len = img_len > cut ? img_len - cut : img_len;
   pr_cfg = cfg; pr_events = 0; pr_ended = 0; pr_hash = 14695981039346656037ULL; pr_rowbytes = 0;
   memset(pr_disp, 0, sizeof pr_disp);
   pr_png = p;
   printf("%s config %d step %zu cut %zu\n", label, cfg, step, cut);
   if (setjmp(png_jmpbuf(p))) { printf("  failed after %d rows\n", pr_events); png_destroy_read_struct(&p, &i, NULL); return; }
   png_set_progressive_read_fn(p, &pr_cfg, pr_info_cb, pr_row_cb, pr_end_cb);
   printf("  progressive ptr %s\n", png_get_progressive_ptr(p) == (void *)&pr_cfg ? "as set" : "different");
   while (pos < len)
   {
      size_t n = len - pos < step ? len - pos : step;
      png_process_data(p, i, img + pos, n);
      pos += n;
      /* Pausing between calls: nothing is unused, so 0 comes back. */
      if (cfg == 7 || cfg == 8) pr_mix(&(size_t){ png_process_data_pause(p, cfg == 8) }, sizeof(size_t));
   }
   pr_mix(pr_disp, sizeof pr_disp);
   printf("  rows %d ended %d hash %016llx\n", pr_events, pr_ended, pr_hash);
   png_destroy_read_struct(&p, &i, NULL);
}

static void progressive_tests(void)
{
   static const struct { int ct, depth; } kinds[] = {
      { 0, 1 }, { 0, 4 }, { 0, 8 }, { 0, 16 }, { 2, 8 }, { 2, 16 }, { 3, 2 }, { 3, 8 }, { 4, 8 }, { 6, 8 }, { 6, 16 }
   };
   static const size_t steps[] = { 1, 5, 64, 100000 };
   unsigned k; int il, trns, cfg, sz; unsigned s;
   char label[64];
   SECTION("progressive reader");
   for (k = 0; k < sizeof kinds / sizeof kinds[0]; k++)
      for (il = 0; il < 2; il++)
         for (trns = 0; trns < 2; trns++)
         {
            if (trns && (kinds[k].ct == 4 || kinds[k].ct == 6)) continue;
            if (!make_image(kinds[k].ct, kinds[k].depth, il, trns)) continue;
            snprintf(label, sizeof label, "ct %d depth %d%s%s", kinds[k].ct, kinds[k].depth, il ? " interlaced" : "", trns ? " tRNS" : "");
            for (cfg = 0; cfg <= 10; cfg++)
               for (s = 0; s < sizeof steps / sizeof steps[0]; s++)
               {
                  if (trns && cfg > 2 && cfg != 5) continue;
                  progressive_run(label, cfg, steps[s], 0);
               }
            progressive_run(label, 0, 100000, 20);
            progressive_run(label, 1, 7, 50);
            if (trns) continue;
            /* Under 3 pixels wide and at most 4 rows high, a row of pass 0
               also hands on generated rows for passes 2 and 4 (and at
               1 x 2 for pass 6): png_push_process_row's height test. */
            for (sz = 0; sz < 11; sz++)
            {
               static const int sizes[11][2] = { { 19, 21 }, { 3, 3 }, { 1, 9 }, { 9, 1 }, { 33, 17 }, { 4, 5 }, { 2, 6 }, { 5, 5 },
                                                 { 2, 3 }, { 1, 4 }, { 1, 2 } };
               img_w = sizes[sz][0]; img_h = sizes[sz][1];
               if (!make_image(kinds[k].ct, kinds[k].depth, il, 0)) { img_w = 13; img_h = 7; continue; }
               snprintf(label, sizeof label, "ct %d depth %d%s size %dx%d", kinds[k].ct, kinds[k].depth, il ? " interlaced" : "", img_w, img_h);
               for (cfg = 0; cfg <= 10; cfg += (cfg < 2 ? 1 : 2)) progressive_run(label, cfg, 11, 0);
               progressive_run(label, 1, 100000, 0);
               img_w = 13; img_h = 7;
            }
         }
   {
      png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop ri = png_create_info_struct(r);
      unsigned char junk[16] = { 1, 2, 3, 4, 5, 6, 7, 8, 9 };
      printf("NULL args: ");
      png_process_data(NULL, ri, junk, 4); png_process_data(r, NULL, junk, 4);
      printf("pause %zu ptr %s\n", png_process_data_pause(NULL, 0), png_get_progressive_ptr(NULL) ? "set" : "NULL");
      png_progressive_combine_row(NULL, junk, junk);
      printf("skip: %u\n", png_process_data_skip(r));
      if (setjmp(png_jmpbuf(r)) == 0) { png_set_progressive_read_fn(r, NULL, NULL, NULL, NULL); png_process_data(r, ri, junk, 9); }
      else printf("bad signature refused\n");
      png_destroy_read_struct(&r, &ri, NULL);
   }
}

/* ------------------------------------------------------- simplified read: header */

static void simplified_print(const char *label, png_imagep image, int ok)
{
   printf("%s: %s version %u %ux%u format %x flags %x entries %u status %u message \"%s\" opaque %s\n", label, ok ? "ok" : "failed",
      image->version, image->width, image->height, image->format, image->flags, image->colormap_entries, image->warning_or_error,
      image->message, image->opaque ? "set" : "NULL");
}

static void simplified_header(void)
{
   static const struct { int ct, depth; } kinds[] = {
      { 0, 1 }, { 0, 8 }, { 0, 16 }, { 2, 8 }, { 2, 16 }, { 3, 2 }, { 3, 8 }, { 4, 8 }, { 6, 8 }, { 6, 16 }
   };
   unsigned k; int il, trns, v;
   char label[96];
   png_image image;
   FILE *fp;
   SECTION("simplified read header");
   for (k = 0; k < sizeof kinds / sizeof kinds[0]; k++)
      for (il = 0; il < 2; il++)
         for (trns = 0; trns < 2; trns++)
            for (v = 0; v < 7; v++)
            {
               int ok;
               if (trns && (kinds[k].ct == 4 || kinds[k].ct == 6)) continue;
               with_chrm = v == 1 || v == 2 || v == 5; chrm_exact = v == 2; with_srgb = v == 3 || v == 6; with_mdcv = v == 4; with_cicp = v == 5 || v == 6;
               if (!make_image(kinds[k].ct, kinds[k].depth, il, trns)) continue;
               snprintf(label, sizeof label, "ct %d depth %d%s%s variant %d", kinds[k].ct, kinds[k].depth, il ? " interlaced" : "", trns ? " tRNS" : "", v);
               memset(&image, 0xa5, sizeof image); image.version = PNG_IMAGE_VERSION; image.opaque = NULL;
               ok = png_image_begin_read_from_memory(&image, img, img_len);
               simplified_print(label, &image, ok);
               png_image_free(&image);
               printf("  after free: opaque %s\n", image.opaque ? "set" : "NULL");
               if (v == 0)
               {
                  /* The same through a file and through stdio. */
                  fp = fopen("/tmp/api-simplified.png", "wb"); fwrite(img, 1, img_len, fp); fclose(fp);
                  memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
                  ok = png_image_begin_read_from_file(&image, "/tmp/api-simplified.png");
                  simplified_print("  file", &image, ok); png_image_free(&image);
                  fp = fopen("/tmp/api-simplified.png", "rb");
                  memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
                  ok = png_image_begin_read_from_stdio(&image, fp);
                  simplified_print("  stdio", &image, ok); png_image_free(&image); fclose(fp);
               }
            }
   with_chrm = 1; chrm_exact = 0; with_srgb = 0; with_mdcv = 0; with_cicp = 0;
   make_image(2, 8, 0, 0);
   /* Every prefix of the start of the stream, so that a read ends exactly
      where the data does. */
   {
      size_t cut;
      for (cut = 1; cut < img_len; cut++)
      {
         memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
         snprintf(label, sizeof label, "first %zu bytes", cut);
         simplified_print(label, &image, png_image_begin_read_from_memory(&image, img, cut));
         png_image_free(&image);
      }
   }
   /* Two damaged chunks: only the first warning is kept. */
   {
      unsigned char bad[1 << 14]; size_t n; int which;
      for (which = 0; which < 3; which++)
      {
         static const char *names[3][2] = { { "gAMA", "sBIT" }, { "sBIT", "gAMA" }, { "cHRM", "bKGD" } };
         int q;
         memcpy(bad, img, img_len);
         for (q = 0; q < 2; q++)
            for (n = 8; n + 8 < img_len; n++)
               if (memcmp(bad + n, names[which][q], 4) == 0)
               {
                  size_t len = ((size_t)bad[n - 4] << 24) | ((size_t)bad[n - 3] << 16) | ((size_t)bad[n - 2] << 8) | bad[n - 1];
                  bad[n + 4 + len] ^= 0xff;
                  break;
               }
         memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
         snprintf(label, sizeof label, "damaged %s then %s", names[which][0], names[which][1]);
         simplified_print(label, &image, png_image_begin_read_from_memory(&image, bad, img_len));
         png_image_free(&image);
      }
   }
   /* Errors: version, arguments, damaged data, a second begin on a live image. */
   memset(&image, 0, sizeof image); image.version = 2;
   simplified_print("wrong version", &image, png_image_begin_read_from_memory(&image, img, img_len));
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
   simplified_print("NULL memory", &image, png_image_begin_read_from_memory(&image, NULL, img_len));
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
   simplified_print("zero size", &image, png_image_begin_read_from_memory(&image, img, 0));
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
   simplified_print("truncated", &image, png_image_begin_read_from_memory(&image, img, 30));
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
   simplified_print("short signature", &image, png_image_begin_read_from_memory(&image, img, 5));
   { unsigned char junk[64]; memset(junk, 'x', sizeof junk);
     memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
     simplified_print("not a PNG", &image, png_image_begin_read_from_memory(&image, junk, sizeof junk)); }
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
   simplified_print("NULL file name", &image, png_image_begin_read_from_file(&image, NULL));
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
   simplified_print("missing file", &image, png_image_begin_read_from_file(&image, "/tmp/no-such-dir/none.png"));
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
   simplified_print("NULL stdio", &image, png_image_begin_read_from_stdio(&image, NULL));
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
   if (png_image_begin_read_from_memory(&image, img, img_len))
   {
      simplified_print("second begin", &image, png_image_begin_read_from_memory(&image, img, img_len));
      png_image_free(&image);
   }
   printf("NULL image: %d %d %d", png_image_begin_read_from_memory(NULL, img, img_len), png_image_begin_read_from_file(NULL, "x"), png_image_begin_read_from_stdio(NULL, NULL));
   png_image_free(NULL);
   printf(" freed\n");
}

/* ------------------------------------------------------- simplified read: pixels */

static void simplified_read_case(const char *label, unsigned format, int use_bg, int stride_mode, unsigned flags, int cmap_mode)
{
   png_image image;
   png_color bg = { 200, 100, 50 };
   unsigned channels, csize;
   int stride, ok;
   size_t rowbytes, total, cmap_total = 0;
   unsigned char *base, *buf, *cmap = NULL, *cbase = NULL;
   unsigned guard_ok = 1, i;
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
   if (!png_image_begin_read_from_memory(&image, img, img_len)) { printf("%s: begin failed: %s\n", label, image.message); return; }
   image.format = format; image.flags |= flags;
   if (format & PNG_FORMAT_FLAG_COLORMAP)
   {
      /* cmap_mode 1: one entry too few. 2: no colour-map. */
      if (cmap_mode == 1 && image.colormap_entries > 1) image.colormap_entries--;
      cmap_total = (size_t)PNG_IMAGE_SAMPLE_SIZE(format) * 256;
      cbase = (unsigned char *)malloc(cmap_total + 128);
      memset(cbase, 0xab, cmap_total + 128);
      for (i = 0; i < cmap_total; i++) cbase[64 + i] = (unsigned char)(lcg() >> 5);
      cmap = cmap_mode == 2 ? NULL : cbase + 64;
   }
   channels = PNG_IMAGE_PIXEL_CHANNELS(format); csize = PNG_IMAGE_PIXEL_COMPONENT_SIZE(format);
   stride = stride_mode == 0 ? 0 : stride_mode == 1 ? (int)(image.width * channels + 5) : -(int)(image.width * channels + 3);
   rowbytes = (size_t)(stride ? (stride < 0 ? -stride : stride) : (int)(image.width * channels)) * csize;
   total = rowbytes * image.height;
   base = (unsigned char *)malloc(total + 128);
   memset(base, 0xab, total + 128);
   /* The pixels start as noise: composing on a row combines with it. */
   for (i = 0; i < total; i++) base[64 + i] = (unsigned char)(lcg() >> 3);
   buf = base + 64;
   ok = png_image_finish_read(&image, use_bg ? &bg : NULL, buf, stride, cmap);
   for (i = 0; i < 64; i++) if (base[i] != 0xab || base[64 + total + i] != 0xab) guard_ok = 0;
   if (cbase) for (i = 0; i < 64; i++) if (cbase[i] != 0xab || cbase[64 + cmap_total + i] != 0xab) guard_ok = 0;
   printf("%s format %02x stride %d bg %d cmap %d: %s status %u message \"%s\" opaque %s guard %s entries %u pixels %016llx colormap %016llx\n", label, format, stride, use_bg, cmap_mode,
      ok ? "ok" : "failed", image.warning_or_error, image.message, image.opaque ? "set" : "NULL", guard_ok ? "intact" : "DAMAGED",
      image.colormap_entries, fnv64(buf, total), cbase ? fnv64(cbase + 64, cmap_total) : 0ULL);
   free(base); free(cbase);
}

/* png_image_finish_read reads the background only where it removes alpha:
   for an output with alpha, a pointer that is not readable is never read. */
static void simplified_background_unread(void)
{
   png_image a;
   static png_byte out[4 * 64 * 64];
   int ok;
   SECTION("simplified read: background not read");
   make_image(6, 8, 0, 0);
   memset(&a, 0, sizeof a); a.version = PNG_IMAGE_VERSION;
   if (!png_image_begin_read_from_memory(&a, img, img_len)) { printf("begin failed: %s\n", a.message); return; }
   a.format = PNG_FORMAT_RGBA;
   ok = png_image_finish_read(&a, (png_const_colorp)(size_t)8, out, 0, NULL);
   printf("RGBA with an unreadable background: %d %s\n", ok, a.message);
}

/* png_image_finish_read's argument checks: each refuses before a row is
   read, with its own message, and frees the image. */
static void simplified_finish_read_refusals(void)
{
   png_image a;
   static png_byte out[4 * 64 * 64];
   int k, ok;
   SECTION("simplified read: argument refusals");
   make_image(6, 8, 0, 0);
   for (k = 0; k < 4; k++) {
      memset(&a, 0, sizeof a); a.version = PNG_IMAGE_VERSION;
      if (!png_image_begin_read_from_memory(&a, img, img_len)) { printf("begin failed: %s\n", a.message); return; }
      a.format = PNG_FORMAT_RGBA;
      if (k == 0) {
         a.width = 0x20000000u;  /* 4 channels: width * channels passes 0x7fffffff */
         ok = png_image_finish_read(&a, NULL, out, 0, NULL);
      } else if (k == 1) {
         ok = png_image_finish_read(&a, NULL, NULL, 0, NULL);
      } else if (k == 2) {
         a.height = 0xffffffffu;  /* times any row of 4 or more bytes passes 32 bits */
         ok = png_image_finish_read(&a, NULL, out, 0, NULL);
      } else {
         a.format = PNG_FORMAT_RGBA_COLORMAP;
         ok = png_image_finish_read(&a, NULL, out, 0, NULL);
      }
      printf("refusal %d: %d \"%s\" opaque %s\n", k, ok, a.message, a.opaque ? "set" : "NULL");
   }
}

/* png_image_read_colormap's plan sizes: each plan refuses one entry below
   its size, with its own message, and accepts its size. simplified_pixels
   gives every plan 255 entries, below only the 256 entry plans. */
static void simplified_colormap_sizes(void)
{
   static const struct { int ct, trns; unsigned format, entries; } cases[] = {
      { 2, 0, PNG_FORMAT_RGB_COLORMAP, 215 }, { 2, 0, PNG_FORMAT_RGB_COLORMAP, 216 },
      { 6, 0, PNG_FORMAT_RGBA_COLORMAP, 243 }, { 6, 0, PNG_FORMAT_RGBA_COLORMAP, 244 },
      { 6, 0, PNG_FORMAT_RGB_COLORMAP, 243 }, { 6, 0, PNG_FORMAT_RGB_COLORMAP, 244 },
      { 2, 1, PNG_FORMAT_RGB_COLORMAP, 243 }, { 2, 1, PNG_FORMAT_RGB_COLORMAP, 244 },
      { 0, 0, PNG_FORMAT_GA | PNG_FORMAT_FLAG_COLORMAP, 255 }, { 4, 0, PNG_FORMAT_GA | PNG_FORMAT_FLAG_COLORMAP, 256 },
      { 4, 0, PNG_FORMAT_RGB_COLORMAP, 255 }, { 2, 0, PNG_FORMAT_GA | PNG_FORMAT_FLAG_COLORMAP, 255 },
   };
   static png_byte out[4 * 64 * 64], cmap[4 * 256];
   png_image a;
   png_color bg = { 200, 100, 50 };
   unsigned k;
   int ok;
   SECTION("simplified read: colour-map sizes");
   for (k = 0; k < sizeof cases / sizeof cases[0]; k++) {
      if (!make_image(cases[k].ct, 8, 0, cases[k].trns)) continue;
      memset(&a, 0, sizeof a); a.version = PNG_IMAGE_VERSION;
      if (!png_image_begin_read_from_memory(&a, img, img_len)) { printf("begin failed: %s\n", a.message); continue; }
      a.format = cases[k].format; a.colormap_entries = cases[k].entries;
      ok = png_image_finish_read(&a, &bg, out, 0, cmap);
      printf("ct %d tRNS %d format %02x entries %u: %d \"%s\" entries %u\n", cases[k].ct, cases[k].trns,
         cases[k].format, cases[k].entries, ok, a.message, a.colormap_entries);
      png_image_free(&a);
   }
}

static void simplified_pixels(void)
{
   static const struct { int ct, depth; } kinds[] = {
      { 0, 1 }, { 0, 8 }, { 0, 16 }, { 2, 8 }, { 2, 16 }, { 3, 8 }, { 4, 8 }, { 6, 8 }, { 6, 16 }
   };
   unsigned k, f; int il, trns, v;
   char label[96];
   SECTION("simplified read pixels");
   for (k = 0; k < sizeof kinds / sizeof kinds[0]; k++)
      for (il = 0; il < 2; il++)
         for (trns = 0; trns < 2; trns++)
            for (v = 0; v < 3; v++)
            {
               if (trns && (kinds[k].ct == 4 || kinds[k].ct == 6)) continue;
               with_chrm = 0; with_gama = v != 0; gama_value = v == 2 ? 100000 : 45455;
               if (!make_image(kinds[k].ct, kinds[k].depth, il, trns)) continue;
               for (f = 0; f < 0x80; f++)
               {
                  int bgs;
                  snprintf(label, sizeof label, "ct %d depth %d%s%s gamma %d", kinds[k].ct, kinds[k].depth, il ? " il" : "", trns ? " tRNS" : "", v);
                  for (bgs = 0; bgs < 2; bgs++)
                  {
                     if (bgs && (f & (PNG_FORMAT_FLAG_ALPHA | PNG_FORMAT_FLAG_LINEAR))) continue;
                     simplified_read_case(label, f, bgs, 0, 0, 0);
                  }
                  if ((f & 0x0f) == 0x02 || (f & 0x0f) == 0x07) { simplified_read_case(label, f, 0, 1, 0, 0); simplified_read_case(label, f, 0, 2, 0, 0); }
                  if ((f & 0x0f) == 0x05) simplified_read_case(label, f, 0, 0, 0x04, 0);
                  if (f & PNG_FORMAT_FLAG_COLORMAP) { simplified_read_case(label, f, 1, 0, 0, 1); simplified_read_case(label, f, 0, 0, 0, 2); simplified_read_case(label, f, 0, 1, 0, 0); simplified_read_case(label, f, 0, 2, 0, 0); }
               }
            }
   with_chrm = 1; with_gama = 1; gama_value = 45455;
   /* The palette plan's last tRNS entry transparent (PP1): every
      colour-mapped format, with and without a background. */
   SECTION("simplified read: palette tRNS ending below 255");
   trns_short = 1;
   if (make_image(3, 8, 0, 1))
      for (f = 0; f < 0x80; f++)
         if (f & PNG_FORMAT_FLAG_COLORMAP)
         {
            snprintf(label, sizeof label, "ct 3 depth 8 short tRNS");
            simplified_read_case(label, f, 0, 0, 0, 0);
            if (!(f & PNG_FORMAT_FLAG_ALPHA)) simplified_read_case(label, f, 1, 0, 0, 0);
         }
   trns_short = 0;
}

/* ------------------------------------------------------- simplified write */

static void simplified_write_case(const char *label, unsigned format, int convert8, int stride_mode, unsigned flags, unsigned entries, int mode)
{
   png_image image;
   unsigned channels, csize, i;
   int stride, ok;
   size_t rowbytes, total, size = 0;
   unsigned char *base, *buf, *cmap = NULL, *out = NULL;
   const unsigned w = 11, h = 6;
   memset(&image, 0, sizeof image);
   image.version = PNG_IMAGE_VERSION; image.width = w; image.height = h; image.format = format; image.flags = flags; image.colormap_entries = entries;
   channels = PNG_IMAGE_PIXEL_CHANNELS(format); csize = PNG_IMAGE_PIXEL_COMPONENT_SIZE(format);
   stride = stride_mode == 0 ? 0 : stride_mode == 1 ? (int)(w * channels + 3) : -(int)(w * channels + 2);
   rowbytes = (size_t)(stride ? (stride < 0 ? -stride : stride) : (int)(w * channels)) * csize;
   total = rowbytes * h;
   base = (unsigned char *)malloc(total + 16);
   for (i = 0; i < total + 16; i++) base[i] = (unsigned char)(lcg() >> 4);
   buf = base;
   if (format & PNG_FORMAT_FLAG_COLORMAP)
   {
      unsigned j;
      for (i = 0; i < total; i++) base[i] = (unsigned char)(base[i] % (entries ? entries : 1));
      (void)j;
      cmap = (unsigned char *)malloc(PNG_IMAGE_SAMPLE_SIZE(format) * 256 + 16);
      for (i = 0; i < PNG_IMAGE_SAMPLE_SIZE(format) * 256; i++) cmap[i] = (unsigned char)(lcg() >> 6);
   }
   if (mode == 2)
   {
      FILE *fp = tmpfile();
      unsigned char tmp[1 << 14]; size_t n;
      ok = png_image_write_to_stdio(&image, fp, convert8, buf, stride, cmap);
      rewind(fp); n = fread(tmp, 1, sizeof tmp, fp); fclose(fp);
      printf("%s format %02x conv %d stride %d flags %x entries %u stdio: %s status %u message \"%s\" opaque %s bytes %zu hash %016llx\n", label, format,
         convert8, stride, flags, entries, ok ? "ok" : "failed", image.warning_or_error, image.message, image.opaque ? "set" : "NULL", n, fnv64(tmp, n));
   }
   else
   {
      size_t room = 0;
      ok = png_image_write_to_memory(&image, NULL, &size, convert8, buf, stride, cmap);
      if (ok && mode == 1 && size > 1) room = size - 1; else if (mode == 3) room = size; else room = size + 7;
      if (ok)
      {
         out = (unsigned char *)malloc(room + 16); memset(out, 0xcd, room + 16);
         { png_image again = image; size_t given = room; again.opaque = NULL; again.warning_or_error = 0; again.message[0] = 0;
           ok = png_image_write_to_memory(&again, out, &room, convert8, buf, stride, cmap);
           /* The byte just past the buffer the writer was given: never written. */
           printf("past %02x ", out[given]);
           printf("%s format %02x conv %d stride %d flags %x entries %u memory: %s size %zu room %zu status %u message \"%s\" hash %016llx guard %02x\n", label, format,
              convert8, stride, flags, entries, ok ? "ok" : "failed", size, room, again.warning_or_error, again.message,
              fnv64(out, ok ? room : 0), out[(ok ? room : 0) + 8]); }
         free(out);
      }
      else printf("%s format %02x conv %d stride %d flags %x entries %u memory: failed status %u message \"%s\" size %zu\n", label, format, convert8, stride, flags, entries,
         image.warning_or_error, image.message, size);
   }
   free(base); free(cmap);
}

static void simplified_writer(void)
{
   unsigned f; int c8;
   char label[32];
   FILE *fp;
   png_image image;
   unsigned char px[64];
   SECTION("simplified write");
   for (f = 0; f < 0x80; f++)
   {
      static const unsigned entries[] = { 1, 2, 3, 5, 16, 17, 100, 256 };
      unsigned e;
      snprintf(label, sizeof label, "w");
      if (f & PNG_FORMAT_FLAG_COLORMAP)
      {
         for (e = 0; e < sizeof entries / sizeof entries[0]; e++) simplified_write_case(label, f, 0, 0, 0, entries[e], 0);
         simplified_write_case(label, f, 0, 1, 0, 17, 0); simplified_write_case(label, f, 0, 2, 0, 5, 1);
         simplified_write_case(label, f, 0, 0, 0, 0, 0); simplified_write_case(label, f, 0, 0, 0x02, 40, 2);
         continue;
      }
      for (c8 = 0; c8 < 2; c8++)
      {
         if (c8 && !(f & PNG_FORMAT_FLAG_LINEAR)) continue;
         simplified_write_case(label, f, c8, 0, 0, 0, 0);
         simplified_write_case(label, f, c8, 1, 0, 0, 2);
         simplified_write_case(label, f, c8, 2, 0, 0, 0);
         simplified_write_case(label, f, c8, 0, 0x01, 0, 0);
         simplified_write_case(label, f, c8, 0, 0x02, 0, 2);
         simplified_write_case(label, f, c8, 0, 0, 0, 1);
         simplified_write_case(label, f, c8, 0, 0, 0, 3);
      }
   }
   /* Alpha values around the thresholds of the un-premultiplication, with
      components at, below and above them. */
   {
      static const unsigned alphas[] = { 0, 1, 126, 127, 128, 129, 254, 255, 256, 257, 32768, 65406, 65407, 65408, 65534, 65535 };
      static const unsigned fmts[] = { PNG_FORMAT_LINEAR_Y_ALPHA, PNG_FORMAT_LINEAR_RGB_ALPHA, PNG_FORMAT_LINEAR_RGB_ALPHA | PNG_FORMAT_FLAG_AFIRST };
      unsigned fi, k, n, c8, kk;
      for (fi = 0; fi < 3; fi++)
         for (c8 = 0; c8 < 2; c8++)
         {
            png_uint_16 data[16 * 4 * 3];
            unsigned channels = PNG_IMAGE_SAMPLE_CHANNELS(fmts[fi]);
            png_image im;
            size_t size = 0;
            unsigned char out[1 << 12];
            size_t room = sizeof out;
            for (kk = 0; kk < 3; kk++)
            {
               memset(data, 0, sizeof data);
               for (k = 0; k < 16; k++)
               {
                  unsigned a = alphas[k], p = 0;
                  unsigned comp[3];
                  comp[0] = kk == 0 ? a : kk == 1 ? (a ? a - 1 : 0) : (a < 65535 ? a + 1 : 65535);
                  comp[1] = a / 2; comp[2] = a / 3 + 1;
                  if (fmts[fi] & PNG_FORMAT_FLAG_AFIRST) data[k * channels] = (png_uint_16)a, p = 1;
                  for (n = 0; n < channels - 1; n++) data[k * channels + p + n] = (png_uint_16)comp[n];
                  if (!(fmts[fi] & PNG_FORMAT_FLAG_AFIRST)) data[k * channels + channels - 1] = (png_uint_16)a;
               }
               memset(&im, 0, sizeof im); im.version = PNG_IMAGE_VERSION; im.width = 16; im.height = 1; im.format = fmts[fi];
               room = sizeof out;
               printf("edge format %02x conv %u variant %u: %d", fmts[fi], c8, kk, png_image_write_to_memory(&im, out, &room, (int)c8, data, 0, NULL));
               printf(" %zu %016llx\n", room, fnv64(out, room));
               (void)size;
            }
         }
   }
   /* Errors. */
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION; image.width = 2; image.height = 2; image.format = PNG_FORMAT_RGB;
   memset(px, 7, sizeof px);
   printf("to_file NULL buffer %d\n", png_image_write_to_file(&image, "/tmp/api-w.png", 0, NULL, 0, NULL));
   printf("message \"%s\" status %u\n", image.message, image.warning_or_error);
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION; image.width = 2; image.height = 2; image.format = PNG_FORMAT_RGB;
   printf("to_file NULL file name %d\n", png_image_write_to_file(&image, NULL, 0, px, 0, NULL));
   printf("message \"%s\" status %u\n", image.message, image.warning_or_error);
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION; image.width = 2; image.height = 2; image.format = PNG_FORMAT_RGB;
   printf("to_file small stride %d message \"%s\"\n", png_image_write_to_file(&image, "/tmp/api-w.png", 0, px, 3, NULL), image.message);
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION; image.width = 2; image.height = 2; image.format = PNG_FORMAT_RGB;
   printf("to_file missing dir %d message \"%s\"\n", png_image_write_to_file(&image, "/tmp/no-such-dir/x.png", 0, px, 0, NULL), image.message);
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION; image.width = 2; image.height = 2; image.format = PNG_FORMAT_RGB;
   printf("to_file ok %d message \"%s\"\n", png_image_write_to_file(&image, "/tmp/api-w.png", 0, px, 0, NULL), image.message);
   { unsigned char back[4096]; size_t n; fp = fopen("/tmp/api-w.png", "rb"); n = fread(back, 1, sizeof back, fp); fclose(fp); printf("file %zu bytes %016llx\n", n, fnv64(back, n)); }
   memset(&image, 0, sizeof image); image.version = 9;
   printf("wrong version %d message \"%s\"\n", png_image_write_to_stdio(&image, stdout, 0, px, 0, NULL), image.message);
   printf("NULL image %d %d %d\n", png_image_write_to_file(NULL, "x", 0, px, 0, NULL), png_image_write_to_stdio(NULL, stdout, 0, px, 0, NULL), png_image_write_to_memory(NULL, NULL, NULL, 0, px, 0, NULL));
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION; image.width = 2; image.height = 2; image.format = PNG_FORMAT_RGB;
   { size_t n = 0; printf("memory NULL bytes %d message \"%s\"\n", png_image_write_to_memory(&image, NULL, NULL, 0, px, 0, NULL), image.message);
     (void)n; }
   /* No buffer and a nonzero size: the size is ignored (nothing is copied),
      and the result is 1 with the PNG's size. */
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION; image.width = 2; image.height = 2; image.format = PNG_FORMAT_RGB;
   { size_t n = 4096; int r = png_image_write_to_memory(&image, NULL, &n, 0, px, 0, NULL);
     printf("memory NULL with size 4096: %d size %zu message \"%s\"\n", r, n, image.message); }
   /* A write that fails inside libpng: a stream opened for reading. */
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION; image.width = 40; image.height = 40; image.format = PNG_FORMAT_GRAY;
   { unsigned char big[1600]; unsigned q; for (q = 0; q < sizeof big; q++) big[q] = (unsigned char)lcg();
     fp = fopen("/tmp/api-w.png", "rb");
     printf("write to a read-only stream %d message \"%s\" status %u opaque %s\n", png_image_write_to_stdio(&image, fp, 0, big, 0, NULL), image.message, image.warning_or_error, image.opaque ? "set" : "NULL");
     fclose(fp); }
   /* A colour-map with no entries, and none given. */
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION; image.width = 2; image.height = 2; image.format = PNG_FORMAT_RGB_COLORMAP; image.colormap_entries = 4;
   printf("no colormap %d message \"%s\"\n", png_image_write_to_memory(&image, NULL, &(size_t){ 0 }, 0, px, 0, NULL), image.message);
   /* The size checks before the IHDR: both refuse before the buffer is read. */
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION; image.width = 0x80000000u; image.height = 1; image.format = PNG_FORMAT_GRAY;
   printf("row stride too large %d message \"%s\"\n", png_image_write_to_memory(&image, NULL, &(size_t){ 0 }, 0, px, 0, NULL), image.message);
   memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION; image.width = 0x40000000u; image.height = 5; image.format = PNG_FORMAT_GRAY;
   printf("memory image too large %d message \"%s\"\n", png_image_write_to_memory(&image, NULL, &(size_t){ 0 }, 0, px, 0, NULL), image.message);
}

/* ------------------------------------------------ cHRM maths, options, I/O state */

static void chrm_maths(void)
{
   static const png_fixed_point sets[][8] = {
      { 31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000 },     /* sRGB */
      { 31270, 32900, 64000, 33000, 21000, 71000, 15000, 6000 },     /* Adobe RGB */
      { 34567, 35850, 73470, 26530, 15960, 84040, 3660, 100 },       /* ProPhoto */
      { 32168, 33767, 71300, 29300, 16500, 83000, 12800, 4400 },     /* ACES AP1 */
      { 32168, 33767, 73470, 26530, 0, 100000, 0, -7700 },           /* ACES AP0 */
      { 31270, 4, 64000, 33000, 30000, 60000, 15000, 6000 },
      { 31270, 5, 64000, 33000, 30000, 60000, 15000, 6000 },
      { 0, 0, 0, 0, 0, 0, 0, 0 },
      { 31270, 32900, 64000, 33000, 64000, 33000, 64000, 33000 },
      { 31270, 32900, 110000, 0, 0, 110000, 0, 0 },
      { 110000, 5, 110000, 0, 0, 110000, 0, 0 },
      { 31270, 32900, 64000, 33000, 30000, 60000, 64000, 33000 },
      { 33333, 33333, 100000, 0, 0, 100000, 0, 0 }
   };
   unsigned k;
   int n;
   SECTION("cHRM maths");
   for (k = 0; k < sizeof sets / sizeof sets[0]; k++)
   {
      png_structp p; png_infop i;
      png_fixed_point v[9]; double d[9]; png_uint_32 r, rd; int j;
      make(&p, &i, 2, 8);
      png_set_cHRM_fixed(p, i, sets[k][0], sets[k][1], sets[k][2], sets[k][3], sets[k][4], sets[k][5], sets[k][6], sets[k][7]);
      r = png_get_cHRM_XYZ_fixed(p, i, &v[0], &v[1], &v[2], &v[3], &v[4], &v[5], &v[6], &v[7], &v[8]);
      rd = png_get_cHRM_XYZ(p, i, &d[0], &d[1], &d[2], &d[3], &d[4], &d[5], &d[6], &d[7], &d[8]);
      printf("set %u: %u %u", k, r, rd);
      if (r) for (j = 0; j < 9; j++) printf(" %d", (int)v[j]);
      if (rd) for (j = 0; j < 9; j++) printf(" %.9g", d[j]);
      printf("\n");
      png_destroy_write_struct(&p, &i);
   }
   for (n = 0; n < 400; n++)
   {
      png_structp p; png_infop i;
      png_fixed_point xy[8], v[9]; png_uint_32 r; int j;
      for (j = 0; j < 8; j++) xy[j] = (png_fixed_point)(lcg() % 120000) - ((n & 7) == 0 ? 5000 : 0);
      if (n & 1) xy[1] = 20000 + (png_fixed_point)(lcg() % 30000);
      make(&p, &i, 2, 8);
      png_set_cHRM_fixed(p, i, xy[0], xy[1], xy[2], xy[3], xy[4], xy[5], xy[6], xy[7]);
      r = png_get_cHRM_XYZ_fixed(p, i, &v[0], &v[1], &v[2], &v[3], &v[4], &v[5], &v[6], &v[7], &v[8]);
      printf("random xy %d: %u", n, r);
      if (r) for (j = 0; j < 9; j++) printf(" %d", (int)v[j]);
      printf("\n");
      png_destroy_write_struct(&p, &i);
   }
   for (n = 0; n < 400; n++)
   {
      png_structp p; png_infop i;
      png_fixed_point x[9], c[8]; png_uint_32 r; int j;
      for (j = 0; j < 9; j++) x[j] = (png_fixed_point)(lcg() % 90000);
      if (n % 5 == 0) x[0] = 2147483647;
      if (n % 7 == 0) { x[0] = 0; x[1] = 0; x[2] = 0; }
      if (n % 11 == 0) x[3] = -(png_fixed_point)(lcg() % 90000);
      make(&p, &i, 2, 8);
      printf("random XYZ %d:", n);
      if (setjmp(png_jmpbuf(p)) == 0)
      {
         png_set_cHRM_XYZ_fixed(p, i, x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8]);
         r = png_get_cHRM_fixed(p, i, &c[0], &c[1], &c[2], &c[3], &c[4], &c[5], &c[6], &c[7]);
         printf(" %u", r);
         if (r) for (j = 0; j < 8; j++) printf(" %d", (int)c[j]);
      }
      printf("\n");
      png_destroy_write_struct(&p, &i);
   }
   {
      png_structp p; png_infop i; png_fixed_point c[8]; png_uint_32 r;
      make(&p, &i, 2, 8);
      png_set_cHRM(p, i, 0.3127, 0.329, 0.64, 0.33, 0.3, 0.6, 0.15, 0.06);
      r = png_get_cHRM_fixed(p, i, &c[0], &c[1], &c[2], &c[3], &c[4], &c[5], &c[6], &c[7]);
      printf("png_set_cHRM: %u %d %d %d %d %d %d %d %d\n", r, c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]);
      png_set_cHRM_XYZ(p, i, 0.4124, 0.2126, 0.0193, 0.3576, 0.7152, 0.1192, 0.1805, 0.0722, 0.9505);
      r = png_get_cHRM_fixed(p, i, &c[0], &c[1], &c[2], &c[3], &c[4], &c[5], &c[6], &c[7]);
      printf("png_set_cHRM_XYZ: %u %d %d %d %d %d %d %d %d\n", r, c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]);
      printf("png_set_cHRM(1e5):");
      if (setjmp(png_jmpbuf(p)) == 0) { png_set_cHRM(p, i, 1e5, 0.3, 0.6, 0.3, 0.3, 0.6, 0.1, 0.1); printf(" stored"); }
      printf("\n");
      printf("png_set_cHRM_XYZ(zero):");
      if (setjmp(png_jmpbuf(p)) == 0) { png_set_cHRM_XYZ(p, i, 0, 0, 0, 0, 0, 0, 0, 0, 0); printf(" stored"); }
      printf("\n");
      printf("png_set_cHRM_XYZ(1e5):");
      if (setjmp(png_jmpbuf(p)) == 0) { png_set_cHRM_XYZ(p, i, 1e5, 0, 0, 0, 0, 0, 0, 0, 0); printf(" stored"); }
      printf("\n");
      printf("NULLs: %u %u %u\n", png_get_cHRM_XYZ_fixed(NULL, i, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL),
         png_get_cHRM_XYZ(p, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL),
         png_get_cHRM_XYZ_fixed(p, i, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL));
      png_set_cHRM_XYZ_fixed(NULL, i, 1, 1, 1, 1, 1, 1, 1, 1, 1);
      png_set_cHRM_XYZ_fixed(p, NULL, 1, 1, 1, 1, 1, 1, 1, 1, 1);
      png_destroy_write_struct(&p, &i);
   }
}

static void options(void)
{
   int opt, v;
   SECTION("png_set_option");
   {
      png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      for (opt = -2; opt <= 18; opt++)
         for (v = 0; v < 3; v++)
            printf("option %d onoff %d: %d\n", opt, v == 2 ? 5 : v, png_set_option(p, opt, v == 2 ? 5 : v));
      for (opt = 0; opt < 16; opt += 2) printf("again %d: %d\n", opt, png_set_option(p, opt, 0));
      png_destroy_read_struct(&p, NULL, NULL);
   }
   printf("NULL: %d\n", png_set_option(NULL, 2, 1));
}

static unsigned long crc_table[256];
static unsigned long crc_of(const unsigned char *b, size_t n)
{
   unsigned long c = 0xffffffffUL; size_t i; int k;
   if (!crc_table[1])
      for (i = 0; i < 256; i++) { unsigned long x = i; for (k = 0; k < 8; k++) x = (x & 1) ? 0xedb88320UL ^ (x >> 1) : x >> 1; crc_table[i] = x; }
   for (i = 0; i < n; i++) c = crc_table[(c ^ b[i]) & 0xff] ^ (c >> 8);
   return c ^ 0xffffffffUL;
}

static size_t put_chunk(unsigned char *out, const char *name, const unsigned char *data, size_t n)
{
   unsigned long c;
   out[0] = (unsigned char)(n >> 24); out[1] = (unsigned char)(n >> 16); out[2] = (unsigned char)(n >> 8); out[3] = (unsigned char)n;
   memcpy(out + 4, name, 4);
   if (n) memcpy(out + 8, data, n);
   c = crc_of(out + 4, 4 + n);
   out[8 + n] = (unsigned char)(c >> 24); out[9 + n] = (unsigned char)(c >> 16); out[10 + n] = (unsigned char)(c >> 8); out[11 + n] = (unsigned char)c;
   return 12 + n;
}

/* A header or a palette that libpng refuses, read and written through the
   simplified API: the call returns 0 with the message, and does not abort. */
static void simplified_refusals(void)
{
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   static const unsigned char idat[10] = { 0x78, 0x9c, 0x63, 0x60, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01 };
   static const struct { const char *label; unsigned char ihdr[13]; int empty_plte; } cases[] = {
      { "bit depth 3", { 0, 0, 0, 1, 0, 0, 0, 1, 3, 0, 0, 0, 0 }, 0 },
      { "interlace 2", { 0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 2 }, 0 },
      { "width over the user limit", { 0, 0x0f, 0x42, 0x41, 0, 0, 0, 1, 8, 0, 0, 0, 0 }, 0 },
      { "empty PLTE", { 0, 0, 0, 1, 0, 0, 0, 1, 8, 3, 0, 0, 0 }, 1 }
   };
   unsigned k;
   png_image image;
   unsigned char *tall;
   SECTION("simplified API: refused headers and palettes");
   for (k = 0; k < sizeof cases / sizeof cases[0]; k++)
   {
      unsigned char png[160]; size_t n = 8; int ok;
      memcpy(png, sig, 8);
      n += put_chunk(png + n, "IHDR", cases[k].ihdr, 13);
      if (cases[k].empty_plte) n += put_chunk(png + n, "PLTE", idat, 0);
      n += put_chunk(png + n, "IDAT", idat, sizeof idat);
      n += put_chunk(png + n, "IEND", idat, 0);
      memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
      ok = png_image_begin_read_from_memory(&image, png, n);
      printf("read, %s: %s status %u message \"%s\"\n", cases[k].label, ok ? "ok" : "failed", image.warning_or_error, image.message);
      png_image_free(&image);
   }
   tall = calloc(1000001, 1);
   if (tall)
   {
      size_t room = 0;
      memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION; image.width = 1; image.height = 1000001; image.format = PNG_FORMAT_GRAY;
      printf("write, height over the user limit: %d message \"%s\"\n", png_image_write_to_memory(&image, NULL, &room, 0, tall, 0, NULL), image.message);
      free(tall);
   }
}

/* PLTE chunks png_handle_PLTE refuses (duplicate, after IDAT, in a gray
   image, a bad length, after tRNS or bKGD in a colour image), the first-IDAT
   gate (no IHDR, a palette image without PLTE, IDAT after another chunk) and
   empty IDATs, each 1 x 1 stream read with png_read_info, png_read_image and
   png_read_end, then with png_process_data in one call. With how 1 the
   sequential read calls png_read_info again after png_read_image, in place
   of png_read_end, so its first-IDAT gate meets an IDAT after another chunk;
   with how 2 both readers keep IDAT as an unknown chunk, which leaves the
   progressive reader in its chunk mode at the next IDAT. */
static void plte_idat_order_case(const char *label, const unsigned char *png, size_t n, int how)
{
   static unsigned char row[16];
   static const png_byte idat_name[5] = { 'I', 'D', 'A', 'T', 0 };
   png_bytep rows[1] = { row };
   png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   png_colorp pal = NULL; int np = 0;
   printf("%s, sequential\n", label);
   memcpy(mem, png, n); mem_len = n; mem_pos = 0;
   png_set_read_fn(p, NULL, mem_read);
   if (how == 2) png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_ALWAYS, idat_name, 1);
   if (setjmp(png_jmpbuf(p)) == 0)
   {
      png_read_info(p, i);
      printf("  PLTE %u", png_get_PLTE(p, i, &pal, &np)); printf(" entries %d\n", np);
      png_read_image(p, rows);
      if (how == 1) { png_read_info(p, i); printf("  read again\n"); }
      else png_read_end(p, i);
      printf("  read, row %02x %02x %02x\n", row[0], row[1], row[2]);
   }
   png_destroy_read_struct(&p, &i, NULL);
   p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   i = png_create_info_struct(p);
   printf("%s, progressive\n", label);
   pr_cfg = 0; pr_events = 0; pr_ended = 0; pr_hash = 14695981039346656037ULL;
   if (how == 2) png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_ALWAYS, idat_name, 1);
   if (setjmp(png_jmpbuf(p)) == 0)
   {
      png_set_progressive_read_fn(p, NULL, pr_info_cb, pr_row_cb, pr_end_cb);
      png_process_data(p, i, (png_bytep)png, n);
      printf("  rows %d ended %d hash %016llx\n", pr_events, pr_ended, pr_hash);
   }
   png_destroy_read_struct(&p, &i, NULL);
}

/* The signature verdict of both readers: the signature with one byte
   changed (a text-mode transfer changes bytes 4 to 7), after
   png_set_sig_bytes of 0 to 8, read with png_read_info and with
   png_process_data in one call and in steps of 1 and 3 bytes (which check
   fewer than 4 bytes at a time). */
static void signature_verdicts(void)
{
   static const unsigned char good[16] = { 137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 'I', 'H', 'D', 'R' };
   static const int bytes[] = { -1, 0, 1, 2, 3, 4, 5, 6, 7, 8 };
   static const int presets[] = { 0, 1, 2, 3, 4, 6, 8 };
   static const size_t steps[] = { 16, 1, 3 };
   unsigned b, s, t;
   SECTION("signature verdicts");
   for (b = 0; b < sizeof bytes / sizeof bytes[0]; b++)
      for (s = 0; s < sizeof presets / sizeof presets[0]; s++)
      {
         unsigned char png[16];
         int pre = presets[s];
         png_structp p; png_infop i;
         memcpy(png, good, sizeof png);
         if (bytes[b] == 8) memset(png, 0, 8);
         else if (bytes[b] >= 0) png[bytes[b]] = bytes[b] == 4 ? 10 : (png_byte)(png[bytes[b]] ^ 0x20);
         printf("byte %d preset %d, sequential\n", bytes[b], pre);
         p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
         i = png_create_info_struct(p);
         memcpy(mem, png, sizeof png); mem_len = sizeof png; mem_pos = (size_t)pre;
         if (setjmp(png_jmpbuf(p)) == 0)
         {
            png_set_sig_bytes(p, pre);
            png_set_read_fn(p, NULL, mem_read);
            png_read_info(p, i);
            printf("  read\n");
         }
         png_destroy_read_struct(&p, &i, NULL);
         for (t = 0; t < sizeof steps / sizeof steps[0]; t++)
         {
            size_t pos = (size_t)pre;
            printf("byte %d preset %d, progressive step %zu\n", bytes[b], pre, steps[t]);
            p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
            i = png_create_info_struct(p);
            if (setjmp(png_jmpbuf(p)) == 0)
            {
               png_set_sig_bytes(p, pre);
               png_set_progressive_read_fn(p, NULL, NULL, NULL, NULL);
               while (pos < sizeof png)
               {
                  size_t n = sizeof png - pos < steps[t] ? sizeof png - pos : steps[t];
                  png_process_data(p, i, png + pos, n);
                  pos += n;
               }
               printf("  read to %zu\n", pos);
            }
            png_destroy_read_struct(&p, &i, NULL);
         }
      }
}

static void plte_idat_order(void)
{
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   static const unsigned char gray[13] = { 0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0 };
   static const unsigned char rgb[13] = { 0, 0, 0, 1, 0, 0, 0, 1, 8, 2, 0, 0, 0 };
   static const unsigned char pal[13] = { 0, 0, 0, 1, 0, 0, 0, 1, 8, 3, 0, 0, 0 };
   /* Two zero bytes (a gray or palette row), and four (an RGB row). */
   static const unsigned char z2[10] = { 0x78, 0x9c, 0x63, 0x60, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01 };
   static const unsigned char z4[15] = { 0x78, 0x01, 0x01, 0x04, 0x00, 0xfb, 0xff, 0, 0, 0, 0, 0x00, 0x04, 0x00, 0x01 };
   static unsigned char entries[771];
   static const unsigned char trns[6] = { 0, 1, 0, 2, 0, 3 };
   static const unsigned char text[6] = { 'k', 0, 'v', 'a', 'l', 'u' };
   static const struct { const char *label; const char *chunks; int how; } cases[] = {
      /* Each letter is a chunk: H gray IHDR, R RGB IHDR, P palette IHDR,
         p a PLTE of 1 entry, 4 a PLTE of 4 bytes, 6 one of 768 bytes, 7 one
         of 771, t tRNS, b bKGD, x tEXt, i an IDAT of the image's row, 0 an
         empty IDAT, e IEND. */
      { "palette, PLTE twice", "Pppie", 0 },
      { "palette, PLTE", "Ppie", 0 },
      { "RGB, PLTE after IDAT", "Ripie", 0 },
      { "gray, PLTE", "Hpie", 0 },
      { "RGB, PLTE of 4 bytes", "R4ie", 0 },
      { "RGB, PLTE of 768 bytes", "R6ie", 0 },
      { "RGB, PLTE of 771 bytes", "R7ie", 0 },
      { "RGB, tRNS then PLTE", "Rtpie", 0 },
      { "RGB, bKGD then PLTE", "Rbpie", 0 },
      { "RGB, PLTE then tRNS", "Rptie", 0 },
      { "no IHDR", "ie", 0 },
      { "palette, no PLTE", "Pie", 0 },
      { "RGB, empty IDAT after the data", "Ri0e", 0 },
      { "RGB, empty IDAT before the data", "R0ie", 0 },
      { "RGB, IDAT after tEXt after IDAT", "Rixie", 0 },
      { "RGB, empty IDAT after tEXt after IDAT", "Rix0e", 0 },
      { "RGB, png_read_info again at IDAT after tEXt", "Rixie", 1 },
      { "RGB, png_read_info again at IDAT", "Riie", 1 },
      { "RGB, IDAT kept, then an empty IDAT", "Ri0e", 2 },
      { "RGB, IDAT kept, then an IDAT", "Riie", 2 },
      { "RGB, IDAT kept, empty first", "R0ie", 2 }
   };
   unsigned k;
   SECTION("PLTE and IDAT order");
   for (k = 0; k < sizeof entries; k++) entries[k] = (unsigned char)(k * 37);
   for (k = 0; k < sizeof cases / sizeof cases[0]; k++)
   {
      static unsigned char png[1200];
      size_t n = 8; const char *c; int ct = 0;
      memcpy(png, sig, 8);
      for (c = cases[k].chunks; *c; c++)
         switch (*c)
         {
            case 'H': ct = 0; n += put_chunk(png + n, "IHDR", gray, 13); break;
            case 'R': ct = 2; n += put_chunk(png + n, "IHDR", rgb, 13); break;
            case 'P': ct = 3; n += put_chunk(png + n, "IHDR", pal, 13); break;
            case 'p': n += put_chunk(png + n, "PLTE", entries, 3); break;
            case '4': n += put_chunk(png + n, "PLTE", entries, 4); break;
            case '6': n += put_chunk(png + n, "PLTE", entries, 768); break;
            case '7': n += put_chunk(png + n, "PLTE", entries, 771); break;
            case 't': n += put_chunk(png + n, "tRNS", trns, 6); break;
            case 'b': n += put_chunk(png + n, "bKGD", trns, 6); break;
            case 'x': n += put_chunk(png + n, "tEXt", text, 6); break;
            case 'i': n += ct == 2 ? put_chunk(png + n, "IDAT", z4, sizeof z4) : put_chunk(png + n, "IDAT", z2, sizeof z2); break;
            case '0': n += put_chunk(png + n, "IDAT", z2, 0); break;
            case 'e': n += put_chunk(png + n, "IEND", z2, 0); break;
         }
      plte_idat_order_case(cases[k].label, png, n, cases[k].how);
   }
}

/* png_handle_iCCP's header: a 1 x 1 RGB image with an iCCP chunk of a
   keyword of `kw` bytes (0 to 80), then a NUL (unless `kw` is 80), the
   method byte and a zlib stream padded with zeros to `total` bytes. The
   reader reads up to 81 bytes with the keyword and wants 11 more ("too
   short"), a keyword of 1 to 79 bytes ("bad keyword") and method 0 ("bad
   compression method"); a chunk past those ends its short stream early. */
static void iccp_head_refusals(void)
{
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   static const unsigned char rgb[13] = { 0, 0, 0, 1, 0, 0, 0, 1, 8, 2, 0, 0, 0 };
   static const unsigned char z4[15] = { 0x78, 0x01, 0x01, 0x04, 0x00, 0xfb, 0xff, 0, 0, 0, 0, 0x00, 0x04, 0x00, 0x01 };
   static const unsigned char z2[10] = { 0x78, 0x9c, 0x63, 0x60, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01 };
   static const struct { int kw, method; unsigned total; } cases[] = {
      { 1, 0, 3 }, { 1, 0, 20 }, { 1, 0, 91 }, { 1, 0, 92 }, { 40, 0, 91 }, { 40, 0, 92 },
      { 0, 0, 120 }, { 79, 0, 120 }, { 80, 0, 120 }, { 78, 0, 120 },
      { 1, 1, 120 }, { 1, 8, 120 }, { 78, 1, 120 }, { 79, 1, 120 }
   };
   unsigned k;
   SECTION("iCCP header refusals");
   for (k = 0; k < sizeof cases / sizeof cases[0]; k++)
   {
      static unsigned char png[400];
      unsigned char data[200];
      size_t n = 8, at;
      char label[80];
      memset(data, 0, sizeof data);
      memset(data, 'k', (size_t)cases[k].kw);
      at = (size_t)cases[k].kw;
      if (cases[k].kw < 80) { data[at++] = 0; data[at++] = (unsigned char)cases[k].method; }
      if (at + sizeof z2 <= cases[k].total) memcpy(data + at, z2, sizeof z2);
      memcpy(png, sig, 8);
      n += put_chunk(png + n, "IHDR", rgb, 13);
      n += put_chunk(png + n, "iCCP", data, cases[k].total);
      n += put_chunk(png + n, "IDAT", z4, sizeof z4);
      n += put_chunk(png + n, "IEND", z4, 0);
      snprintf(label, sizeof label, "iCCP keyword %d method %d length %u", cases[k].kw, cases[k].method, cases[k].total);
      plte_idat_order_case(label, png, n, 0);
   }
}

/* The IDAT readers' outcomes (png_read_IDAT_data, png_process_IDAT_data):
   a 4 x 2 gray image whose image data is `raw` bytes (the two rows are 10)
   in one zlib stored block, cut into `idats` IDAT chunks, with the stream
   whole (mode 0), its Adler-32 wrong (1), an invalid block type (2), a
   preset dictionary (3), junk after the stream in its IDAT (4) or in an
   IDAT of its own (5). Each is read with png_read_info, png_read_image
   and png_read_end, then with png_process_data in one call and in 3 byte
   steps. A case meant to finish that does not prints BROKEN-FIXTURE. */
static void idat_outcomes(void)
{
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   static const unsigned char gray[13] = { 0, 0, 0, 4, 0, 0, 0, 2, 8, 0, 0, 0, 0 };
   static const struct { const char *label; unsigned raw, idats, mode; int finishes; } cases[] = {
      { "whole", 10, 1, 0, 1 },
      { "whole, two IDATs", 10, 2, 0, 1 },
      { "3 bytes short", 7, 1, 0, 0 },
      { "a row short", 5, 1, 0, 0 },
      { "empty", 0, 1, 0, 0 },
      { "4 bytes long", 14, 1, 0, 0 },
      { "4 bytes long, two IDATs", 14, 2, 0, 0 },
      { "a row long", 15, 1, 0, 0 },
      { "wrong Adler-32", 10, 1, 1, 0 },
      { "invalid block", 10, 1, 2, 0 },
      { "preset dictionary", 10, 1, 3, 0 },
      { "junk after the stream", 10, 1, 4, 0 },
      { "junk after the stream in another IDAT", 10, 1, 5, 0 }
   };
   static const size_t steps[] = { 0, 3 };
   unsigned k, s;
   SECTION("IDAT outcomes");
   for (k = 0; k < sizeof cases / sizeof cases[0]; k++)
   {
      static unsigned char png[400];
      unsigned char z[64];
      static unsigned char row0[8], row1[8];
      png_bytep rows[2] = { row0, row1 };
      unsigned long a = 1, b = 0;
      size_t zn = 0, n = 8, j, cut;
      unsigned raw = cases[k].raw, mode = cases[k].mode;
      int done = 0;
      png_structp p; png_infop i;
      z[zn++] = 0x78;
      if (mode == 3) { z[zn++] = 0x20; z[zn++] = 0; z[zn++] = 0; z[zn++] = 0; z[zn++] = 1; }
      else if (mode == 2) { z[zn++] = 0x01; z[zn++] = 0x07; }
      else
      {
         z[zn++] = 0x01;
         z[zn++] = 0x01; z[zn++] = (unsigned char)raw; z[zn++] = 0; z[zn++] = (unsigned char)~raw; z[zn++] = 0xff;
         for (j = 0; j < raw; j++)
         {
            unsigned char c = j % 5 == 0 ? 0 : (unsigned char)(16 * (j / 5) + j % 5);
            z[zn++] = c;
            a = (a + c) % 65521u; b = (b + a) % 65521u;
         }
         if (mode == 1) a ^= 1;
         z[zn++] = (unsigned char)(b >> 8); z[zn++] = (unsigned char)b;
         z[zn++] = (unsigned char)(a >> 8); z[zn++] = (unsigned char)a;
         if (mode == 4) { z[zn++] = 0xaa; z[zn++] = 0x55; }
      }
      memcpy(png, sig, 8);
      n += put_chunk(png + n, "IHDR", gray, 13);
      cut = cases[k].idats == 2 ? zn / 2 : zn;
      n += put_chunk(png + n, "IDAT", z, cut);
      if (cut < zn) n += put_chunk(png + n, "IDAT", z + cut, zn - cut);
      if (mode == 5) n += put_chunk(png + n, "IDAT", (const unsigned char *)"\xaa\x55", 2);
      n += put_chunk(png + n, "IEND", z, 0);
      printf("IDAT %s, sequential\n", cases[k].label);
      memset(row0, 0xee, sizeof row0); memset(row1, 0xee, sizeof row1);
      memcpy(mem, png, n); mem_len = n; mem_pos = 0;
      p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      i = png_create_info_struct(p);
      png_set_read_fn(p, NULL, mem_read);
      if (setjmp(png_jmpbuf(p)) == 0)
      {
         png_read_info(p, i);
         png_read_image(p, rows);
         png_read_end(p, i);
         done = 1;
         printf("  read, rows %02x%02x%02x%02x %02x%02x%02x%02x\n", row0[0], row0[1], row0[2], row0[3],
                row1[0], row1[1], row1[2], row1[3]);
      }
      png_destroy_read_struct(&p, &i, NULL);
      if (cases[k].finishes && !done) printf("BROKEN-FIXTURE IDAT outcomes %s\n", cases[k].label);
      for (s = 0; s < sizeof steps / sizeof steps[0]; s++)
      {
         size_t pos = 0;
         printf("IDAT %s, progressive in %s\n", cases[k].label, steps[s] ? "3 byte steps" : "one call");
         p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
         i = png_create_info_struct(p);
         pr_cfg = 0; pr_events = 0; pr_ended = 0; pr_hash = 14695981039346656037ULL;
         if (setjmp(png_jmpbuf(p)) == 0)
         {
            png_set_progressive_read_fn(p, NULL, pr_info_cb, pr_row_cb, pr_end_cb);
            while (pos < n)
            {
               size_t m = steps[s] && n - pos > steps[s] ? steps[s] : n - pos;
               png_process_data(p, i, png + pos, m);
               pos += m;
            }
            printf("  rows %d ended %d hash %016llx\n", pr_events, pr_ended, pr_hash);
            if (cases[k].finishes && (pr_events != 2 || !pr_ended))
               printf("BROKEN-FIXTURE IDAT outcomes %s progressive\n", cases[k].label);
         }
         else if (cases[k].finishes)
            printf("BROKEN-FIXTURE IDAT outcomes %s progressive\n", cases[k].label);
         png_destroy_read_struct(&p, &i, NULL);
      }
   }
}

/* png_process_IDAT_data's end-of-image test after the last pass: a 4 x 2
   gray Adam7 image (passes 0, 3, 5 and 6 have rows: 2, 2, 3 and 5 bytes
   with their filter bytes) whose image data is `raw` bytes in one zlib
   stored block, read with png_process_data in one call and in 3 byte
   steps, without and with png_set_interlace_handling. Past pass 6 the row
   count is still the last pass's, so only the pass ends the image. */
static void idat_past_adam7(void)
{
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   static const unsigned char gray[13] = { 0, 0, 0, 4, 0, 0, 0, 2, 8, 0, 0, 0, 1 };
   static const struct { const char *label; unsigned raw; } cases[] = {
      { "whole", 12 }, { "4 bytes long", 16 }, { "a row long", 17 }
   };
   static const size_t steps[] = { 0, 3 };
   unsigned k, s, cfg;
   SECTION("IDAT past an Adam7 image");
   for (k = 0; k < sizeof cases / sizeof cases[0]; k++)
   {
      static unsigned char png[200];
      unsigned char z[64];
      unsigned long a = 1, b = 0;
      size_t zn = 0, n = 8, j;
      unsigned raw = cases[k].raw;
      z[zn++] = 0x78; z[zn++] = 0x01;
      z[zn++] = 0x01; z[zn++] = (unsigned char)raw; z[zn++] = 0; z[zn++] = (unsigned char)~raw; z[zn++] = 0xff;
      for (j = 0; j < raw; j++)
      {
         unsigned char c = (j == 0 || j == 2 || j == 4 || j == 7) ? 0 : (unsigned char)(16 * j + 1);
         z[zn++] = c;
         a = (a + c) % 65521u; b = (b + a) % 65521u;
      }
      z[zn++] = (unsigned char)(b >> 8); z[zn++] = (unsigned char)b;
      z[zn++] = (unsigned char)(a >> 8); z[zn++] = (unsigned char)a;
      memcpy(png, sig, 8);
      n += put_chunk(png + n, "IHDR", gray, 13);
      n += put_chunk(png + n, "IDAT", z, zn);
      n += put_chunk(png + n, "IEND", z, 0);
      for (cfg = 0; cfg < 2; cfg++)
         for (s = 0; s < sizeof steps / sizeof steps[0]; s++)
         {
            size_t pos = 0;
            png_structp p; png_infop i;
            printf("Adam7 IDAT %s, %s, progressive in %s\n", cases[k].label, cfg ? "handling" : "no handling",
                   steps[s] ? "3 byte steps" : "one call");
            p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
            i = png_create_info_struct(p);
            pr_cfg = (int)cfg; pr_events = 0; pr_ended = 0; pr_hash = 14695981039346656037ULL;
            if (setjmp(png_jmpbuf(p)) == 0)
            {
               png_set_progressive_read_fn(p, NULL, pr_info_cb, pr_row_cb, pr_end_cb);
               while (pos < n)
               {
                  size_t m = steps[s] && n - pos > steps[s] ? steps[s] : n - pos;
                  png_process_data(p, i, png + pos, m);
                  pos += m;
               }
               printf("  rows %d ended %d hash %016llx\n", pr_events, pr_ended, pr_hash);
            }
            else
               printf("  error, rows %d\n", pr_events);
            png_destroy_read_struct(&p, &i, NULL);
         }
   }
}

/* png_handle_iCCP's profile layout: a 1 x 1 RGB image whose iCCP chunk
   holds a profile of `total` bytes with `tags` tags (tag 0 at `start0`,
   tag 1 at 176, 20 bytes each), compressed as one zlib stored block of its
   first `sent` bytes (fewer cuts the profile short in its table or body,
   more sends bytes after it). The reader inflates the 132 byte header,
   then the 12 byte entries of the tag table, then the body to the end;
   each accepted profile prints its length and a hash of its bytes. Both
   readers read each image to its end; a case meant to be accepted whose
   profile is missing, or a read that does not finish, prints a
   BROKEN-FIXTURE line. */
static int layout_found;
static void iccp_layout_seen(png_structp p, png_infop i)
{
   png_charp name = NULL; png_bytep prof = NULL; png_uint_32 len = 0, k; int comp = 0;
   unsigned long long h = 14695981039346656037ULL;
   if (png_get_iCCP(p, i, &name, &comp, &prof, &len) && prof != NULL)
   {
      for (k = 0; k < len; k++) h = (h ^ prof[k]) * 1099511628211ULL;
      printf("  iCCP '%s', %u bytes, hash %016llx\n", name, (unsigned)len, h);
      layout_found = 1;
   }
   else printf("  no iCCP\n");
}
static void iccp_layout_info_cb(png_structp p, png_infop i) { iccp_layout_seen(p, i); png_start_read_image(p); }

static void iccp_profile_layout(void)
{
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   static const unsigned char rgb[13] = { 0, 0, 0, 1, 0, 0, 0, 1, 8, 2, 0, 0, 0 };
   static const unsigned char z4[15] = { 0x78, 0x01, 0x01, 0x04, 0x00, 0xfb, 0xff, 0, 0, 0, 0, 0x00, 0x04, 0x00, 0x01 };
   static const unsigned char d50[12] = { 0, 0, 0xf6, 0xd6, 0, 1, 0, 0, 0, 0, 0xd3, 0x2d };
   static const struct { const char *label; unsigned total, tags, start0, start1, sent; int accepted; } cases[] = {
      { "no tags", 132, 0, 0, 0, 132, 1 },
      { "two tags", 196, 2, 156, 176, 196, 1 },
      { "one tag, no body", 144, 1, 132, 0, 144, 1 },
      { "a tag past the end", 196, 2, 156, 180, 196, 0 },
      { "a tag offset not a multiple of 4", 196, 2, 158, 176, 196, 1 },
      { "too many tags for the length", 196, 6, 156, 176, 196, 0 },
      { "cut short in the table", 196, 2, 156, 176, 140, 0 },
      { "cut short in the body", 196, 2, 156, 176, 180, 0 },
      { "a stream 8 bytes longer than the profile", 196, 2, 156, 176, 204, 1 },
      /* Chunks over the reader's 1024 byte input buffer, read in pieces. */
      { "a 3000 byte profile", 3000, 2, 156, 176, 3000, 1 },
      { "a 3000 byte profile cut short in the body", 3000, 2, 156, 176, 2000, 0 }
   };
   unsigned k, j;
   SECTION("iCCP profile layout");
   for (k = 0; k < sizeof cases / sizeof cases[0]; k++)
   {
      static unsigned char png[3400];
      static unsigned char row[3];
      static unsigned char prof[3008], data[3100];
      unsigned sent = cases[k].sent, a = 1, b = 0;
      size_t n = 8, at = 0;
      png_bytep rows[1] = { row };
      png_structp p;
      png_infop i;
      volatile int finished = 0;
      memset(prof, 0, sizeof prof);
      for (j = 132; j < sizeof prof; j++) prof[j] = (unsigned char)(j * 37 + 11);
      prof[0] = (unsigned char)(cases[k].total >> 24); prof[1] = (unsigned char)(cases[k].total >> 16);
      prof[2] = (unsigned char)(cases[k].total >> 8); prof[3] = (unsigned char)cases[k].total;
      prof[8] = 2;
      memcpy(prof + 12, "mntr", 4); memcpy(prof + 16, "RGB ", 4); memcpy(prof + 20, "XYZ ", 4);
      memcpy(prof + 36, "acsp", 4); memcpy(prof + 68, d50, 12);
      prof[131] = (unsigned char)cases[k].tags;
      for (j = 0; j < cases[k].tags && j < 2; j++)
      {
         unsigned start = j == 0 ? cases[k].start0 : cases[k].start1, len = cases[k].total == 144 ? 12 : 20;
         unsigned char *e = prof + 132 + 12 * j;
         memcpy(e, j == 0 ? "wtpt" : "desc", 4);
         e[4] = 0; e[5] = 0; e[6] = (unsigned char)(start >> 8); e[7] = (unsigned char)start;
         e[8] = 0; e[9] = 0; e[10] = 0; e[11] = (unsigned char)len;
      }
      memcpy(data, "layout", 6); at = 6; data[at++] = 0; data[at++] = 0;
      data[at++] = 0x78; data[at++] = 0x01; data[at++] = 0x01;
      data[at++] = (unsigned char)sent; data[at++] = (unsigned char)(sent >> 8);
      data[at++] = (unsigned char)~sent; data[at++] = (unsigned char)(~sent >> 8);
      for (j = 0; j < sent; j++)
      {
         data[at++] = prof[j];
         a = (a + prof[j]) % 65521u; b = (b + a) % 65521u;
      }
      data[at++] = (unsigned char)(b >> 8); data[at++] = (unsigned char)b;
      data[at++] = (unsigned char)(a >> 8); data[at++] = (unsigned char)a;
      memcpy(png, sig, 8);
      n += put_chunk(png + n, "IHDR", rgb, 13);
      n += put_chunk(png + n, "iCCP", data, at);
      n += put_chunk(png + n, "IDAT", z4, sizeof z4);
      n += put_chunk(png + n, "IEND", z4, 0);
      printf("iCCP %s, sequential\n", cases[k].label);
      layout_found = 0;
      p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      i = png_create_info_struct(p);
      memcpy(mem, png, n); mem_len = n; mem_pos = 0;
      png_set_read_fn(p, NULL, mem_read);
      if (setjmp(png_jmpbuf(p)) == 0)
      {
         png_read_info(p, i);
         iccp_layout_seen(p, i);
         png_read_image(p, rows);
         png_read_end(p, i);
         finished = 1;
         printf("  read, row %02x %02x %02x\n", row[0], row[1], row[2]);
      }
      png_destroy_read_struct(&p, &i, NULL);
      if (!finished || (cases[k].accepted && !layout_found)) printf("BROKEN-FIXTURE iCCP-layout %s sequential\n", cases[k].label);
      printf("iCCP %s, progressive\n", cases[k].label);
      layout_found = 0;
      pr_cfg = 0; pr_events = 0; pr_ended = 0; pr_hash = 14695981039346656037ULL;
      p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      i = png_create_info_struct(p);
      if (setjmp(png_jmpbuf(p)) == 0)
      {
         png_set_progressive_read_fn(p, NULL, iccp_layout_info_cb, pr_row_cb, pr_end_cb);
         png_process_data(p, i, png, n);
         printf("  rows %d ended %d hash %016llx\n", pr_events, pr_ended, pr_hash);
      }
      png_destroy_read_struct(&p, &i, NULL);
      if (!pr_ended || pr_events != 1 || (cases[k].accepted && !layout_found)) printf("BROKEN-FIXTURE iCCP-layout %s progressive\n", cases[k].label);
   }
}

/* png_handle_IHDR's decode: width and height at the edges of
   PNG_UINT_31_MAX ("PNG unsigned integer out of range" above it), and the
   five byte fields as png_get_IHDR returns them, for RGB 8 bit images
   (Adam7 and not) and a 16 bit gray-alpha one. The 1 x 1 images carry one
   complete row (a zlib stored block of the filter byte and the samples)
   and are read to the end by both readers; one that does not finish prints
   a BROKEN-FIXTURE line, which ci/abi.sh fails on. */
static void ihdr_decode(void)
{
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   static const unsigned char samples[8] = { 0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0 };
   static const struct { png_uint_32 w, h; unsigned char depth, ct, interlace; } cases[] = {
      { 1, 1, 8, 2, 0 }, { 1, 1, 8, 2, 1 }, { 1, 1, 16, 4, 0 }, { 1, 1, 16, 4, 1 },
      { 0x7fffffffu, 1, 8, 2, 0 }, { 1, 0x7fffffffu, 8, 2, 0 },
      { 0x80000000u, 1, 8, 2, 0 }, { 1, 0x80000000u, 8, 2, 0 }, { 0xffffffffu, 0xffffffffu, 8, 2, 0 }
   };
   unsigned k;
   SECTION("IHDR decode");
   for (k = 0; k < sizeof cases / sizeof cases[0]; k++)
   {
      static unsigned char png[200];
      static unsigned char rowbuf[16];
      unsigned char hdr[13], z[32];
      /* One 1 x 1 row: the filter byte (0) and 3 bytes (RGB 8) or 4 (gray-alpha 16). */
      unsigned row_len = cases[k].ct == 4 ? 5u : 4u, j, a = 1, b = 0;
      size_t n = 8, zn = 0;
      char label[80];
      png_structp p;
      png_infop i;
      png_uint_32 w = 0, h = 0;
      int depth = -1, ct = -1, il = -1, cm = -1, fm = -1;
      int one_by_one = cases[k].w == 1 && cases[k].h == 1;
      volatile int finished = 0;
      hdr[0] = (unsigned char)(cases[k].w >> 24); hdr[1] = (unsigned char)(cases[k].w >> 16);
      hdr[2] = (unsigned char)(cases[k].w >> 8); hdr[3] = (unsigned char)cases[k].w;
      hdr[4] = (unsigned char)(cases[k].h >> 24); hdr[5] = (unsigned char)(cases[k].h >> 16);
      hdr[6] = (unsigned char)(cases[k].h >> 8); hdr[7] = (unsigned char)cases[k].h;
      hdr[8] = cases[k].depth; hdr[9] = cases[k].ct; hdr[10] = 0; hdr[11] = 0; hdr[12] = cases[k].interlace;
      z[zn++] = 0x78; z[zn++] = 0x01; z[zn++] = 0x01;
      z[zn++] = (unsigned char)row_len; z[zn++] = 0; z[zn++] = (unsigned char)~row_len; z[zn++] = 0xff;
      for (j = 0; j < row_len; j++)
      {
         unsigned char c = j == 0 ? 0 : samples[j - 1];
         z[zn++] = c;
         a = (a + c) % 65521u; b = (b + a) % 65521u;
      }
      z[zn++] = (unsigned char)(b >> 8); z[zn++] = (unsigned char)b;
      z[zn++] = (unsigned char)(a >> 8); z[zn++] = (unsigned char)a;
      memcpy(png, sig, 8);
      n += put_chunk(png + n, "IHDR", hdr, 13);
      n += put_chunk(png + n, "IDAT", z, zn);
      n += put_chunk(png + n, "IEND", z, 0);
      snprintf(label, sizeof label, "IHDR %u x %u depth %u type %u interlace %u", (unsigned)cases[k].w,
               (unsigned)cases[k].h, cases[k].depth, cases[k].ct, cases[k].interlace);
      printf("%s, header\n", label);
      p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      i = png_create_info_struct(p);
      png_set_user_limits(p, 0x7fffffffu, 0x7fffffffu);
      memcpy(mem, png, n); mem_len = n; mem_pos = 0;
      png_set_read_fn(p, NULL, mem_read);
      if (setjmp(png_jmpbuf(p)) == 0)
      {
         png_read_info(p, i);
         png_get_IHDR(p, i, &w, &h, &depth, &ct, &il, &cm, &fm);
         printf("  %u %u %d %d %d %d %d passes %d\n", (unsigned)w, (unsigned)h, depth, ct, il, cm, fm,
                png_set_interlace_handling(p));
         if (one_by_one)
         {
            png_bytep rows[1] = { rowbuf };
            memset(rowbuf, 0, sizeof rowbuf);
            png_read_image(p, rows);
            png_read_end(p, i);
            printf("  row %02x %02x %02x %02x\n", rowbuf[0], rowbuf[1], rowbuf[2], rowbuf[3]);
            finished = 1;
         }
      }
      png_destroy_read_struct(&p, &i, NULL);
      if (one_by_one)
      {
         plte_idat_order_case(label, png, n, 0);
         if (!finished || pr_events != 1 || !pr_ended) printf("BROKEN-FIXTURE ihdr-decode %s\n", label);
      }
   }
}

/* The PNGv3 precedence of the chunk gamma (cICP, sRGB, gAMA: gAMA fills
   only an empty one, sRGB keeps one only after a cICP) and mDCV's values:
   a 4 x 1 8 bit gray image with gAMA (1.0), sRGB, cICP and mDCV chunks in
   each order given, read with png_read_info (the mDCV values) and through
   the simplified API into 16 bit linear gray, whose values follow the
   chunk gamma. */
static void chunk_gamma_order(void)
{
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   static const unsigned char gray4[13] = { 0, 0, 0, 4, 0, 0, 0, 1, 8, 0, 0, 0, 0 };
   static const unsigned char gama[4] = { 0, 1, 0x86, 0xa0 };
   static const unsigned char srgb[1] = { 0 };
   static const unsigned char cicp[4] = { 1, 13, 0, 1 };
   static const unsigned char mdcv[24] = { 0x8a, 0x48, 0x39, 0x08, 0x21, 0x34, 0x9b, 0xaa, 0x19, 0x96, 0x08, 0xfc,
                                           0x3d, 0x13, 0x40, 0x42, 0x00, 0x98, 0x96, 0x80, 0x00, 0x00, 0x00, 0x01 };
   static const char *orders[] = { "g", "s", "sg", "gs", "cs", "gcs", "cg", "csg", "m", "gm" };
   unsigned char idat[16] = { 0x78, 0x01, 0x01, 0x05, 0x00, 0xfa, 0xff, 0, 0, 0x40, 0x80, 0xff };
   unsigned long a = 1, b = 0;
   unsigned k;
   SECTION("chunk gamma order and mDCV");
   for (k = 7; k < 12; k++) { a = (a + idat[k]) % 65521; b = (b + a) % 65521; }
   idat[12] = (unsigned char)(b >> 8); idat[13] = (unsigned char)b; idat[14] = (unsigned char)(a >> 8); idat[15] = (unsigned char)a;
   for (k = 0; k < sizeof orders / sizeof orders[0]; k++)
   {
      static unsigned char png[300];
      size_t n = 8; const char *c;
      png_image image;
      png_uint_16 out[4] = { 0, 0, 0, 0 };
      png_structp p; png_infop i;
      memcpy(png, sig, 8);
      n += put_chunk(png + n, "IHDR", gray4, 13);
      for (c = orders[k]; *c; c++)
         switch (*c)
         {
            case 'g': n += put_chunk(png + n, "gAMA", gama, 4); break;
            case 's': n += put_chunk(png + n, "sRGB", srgb, 1); break;
            case 'c': n += put_chunk(png + n, "cICP", cicp, 4); break;
            case 'm': n += put_chunk(png + n, "mDCV", mdcv, 24); break;
         }
      n += put_chunk(png + n, "IDAT", idat, sizeof idat);
      n += put_chunk(png + n, "IEND", idat, 0);
      printf("order %s:\n", orders[k]);
      p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      i = png_create_info_struct(p);
      memcpy(mem, png, n); mem_len = n; mem_pos = 0;
      png_set_read_fn(p, NULL, mem_read);
      if (setjmp(png_jmpbuf(p)) == 0)
      {
         png_fixed_point m[8] = { 0, 0, 0, 0, 0, 0, 0, 0 };
         png_uint_32 maxdl = 0, mindl = 0;
         png_read_info(p, i);
         if (png_get_mDCV_fixed(p, i, &m[0], &m[1], &m[2], &m[3], &m[4], &m[5], &m[6], &m[7], &maxdl, &mindl))
            printf("  mDCV white %d %d red %d %d green %d %d blue %d %d lum %u %u\n", m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7], maxdl, mindl);
      }
      png_destroy_read_struct(&p, &i, NULL);
      memset(&image, 0, sizeof image); image.version = PNG_IMAGE_VERSION;
      if (png_image_begin_read_from_memory(&image, png, n))
      {
         image.format = PNG_FORMAT_LINEAR_Y;
         if (png_image_finish_read(&image, NULL, out, 0, NULL))
            printf("  linear %u %u %u %u\n", out[0], out[1], out[2], out[3]);
         else printf("  finish: %s\n", image.message);
      }
      else printf("  begin: %s\n", image.message);
      png_image_free(&image);
   }
}

/* ------------------------------------------------------- simplified read: moved images */

/* png_image_finish_read works on the png_image it is given, which need not
   be where png_image_begin_read_* left it. Only a stdio read can be moved
   in libpng: a memory read finds its data through the png_image it began
   in. Every case here finishes without an error, which libpng would raise
   through the png_image the read began in. */
static void simplified_finish(const char *label, png_imagep image, unsigned format, int stride_sign)
{
   unsigned char *buf, cmap[256 * 4];
   size_t size;
   int ok;
   image->format = format;
   size = PNG_IMAGE_SIZE(*image);
   buf = (unsigned char *)calloc(size ? size : 1, 1);
   ok = png_image_finish_read(image, NULL, buf, stride_sign * (int)PNG_IMAGE_ROW_STRIDE(*image), cmap);
   printf("%s format %02x: %s status %u message \"%s\" opaque %s pixels %016llx\n", label, format, ok ? "ok" : "failed",
      image->warning_or_error, image->message, image->opaque ? "set" : "NULL", fnv64(buf, size));
   free(buf);
}

static FILE *simplified_file(const unsigned char *png, size_t n)
{
   FILE *fp = tmpfile();
   fwrite(png, 1, n, fp);
   rewind(fp);
   return fp;
}

static void simplified_moves(void)
{
   static const unsigned formats[3] = { PNG_FORMAT_RGBA, PNG_FORMAT_GA, PNG_FORMAT_RGB_COLORMAP };
   static unsigned char first[sizeof img], second[sizeof img];
   size_t first_len, second_len;
   png_image a, b, two[2];
   FILE *fp[2];
   unsigned f;
   int order, sign;
   SECTION("simplified read: moved images");
   make_image(2, 8, 0, 0); memcpy(first, img, img_len); first_len = img_len;
   img_w = 5; img_h = 3;
   make_image(2, 8, 1, 0); memcpy(second, img, img_len); second_len = img_len;
   img_w = 13; img_h = 7;
   for (f = 0; f < 3; f++)
   {
      /* Begun in a, finished from a copy after a is cleared. */
      memset(&a, 0, sizeof a); a.version = PNG_IMAGE_VERSION;
      fp[0] = simplified_file(first, first_len);
      if (!png_image_begin_read_from_stdio(&a, fp[0])) { printf("begin failed: %s\n", a.message); fclose(fp[0]); continue; }
      b = a; memset(&a, 0, sizeof a);
      simplified_finish("copied, the first cleared", &b, formats[f], 1);
      fclose(fp[0]);
      /* Two headers read through one png_image, then finished in either order. */
      for (order = 0; order < 2; order++)
      {
         memset(&a, 0, sizeof a); a.version = PNG_IMAGE_VERSION;
         fp[0] = simplified_file(first, first_len);
         png_image_begin_read_from_stdio(&a, fp[0]); two[0] = a;
         memset(&a, 0, sizeof a); a.version = PNG_IMAGE_VERSION;
         fp[1] = simplified_file(second, second_len);
         png_image_begin_read_from_stdio(&a, fp[1]); two[1] = a;
         simplified_finish(order ? "two through one, the second first" : "two through one, in order", &two[order], formats[f], 1);
         simplified_finish("  then the other", &two[1 - order], formats[f], 1);
         fclose(fp[0]); fclose(fp[1]);
      }
      /* A height the application set to 0: no row is read. */
      for (sign = -1; sign <= 1; sign += 2)
      {
         memset(&a, 0, sizeof a); a.version = PNG_IMAGE_VERSION;
         png_image_begin_read_from_memory(&a, first, first_len);
         a.height = 0;
         simplified_finish(sign < 0 ? "height 0, bottom-up" : "height 0, top-down", &a, formats[f], sign);
      }
   }
}

/* Rows not started when the image data arrives: libpng warns and skips the
   data; rows started before the first IDAT data are delivered. */
static int un_mode;
static size_t un_unused;
static void un_info_cb(png_structp p, png_infop i)
{
   (void)i;
   printf("  info callback\n");
   if (un_mode == 1) { un_unused = png_process_data_pause(p, 0); printf("  paused, %zu unused\n", un_unused); }
}

static size_t idat_at(const unsigned char *png, size_t n)
{
   size_t k;
   for (k = 12; k + 4 <= n; k++) if (memcmp(png + k, "IDAT", 4) == 0) return k - 4;
   return n;
}

static void progressive_unstarted(void)
{
   static unsigned char png[sizeof img + 64];
   size_t n, at, k;
   int ztxt, how;
   SECTION("progressive reader: rows not started");
   make_image(2, 8, 0, 0);
   for (ztxt = 0; ztxt < 2; ztxt++)
   {
      at = idat_at(img, img_len);
      memcpy(png, img, at); n = at;
      if (ztxt)
      {
         /* "k", zTXt, then a stored zlib stream of "hello". */
         static const unsigned char z[19] = { 'k', 0, 0, 0x78, 0x01, 0x01, 5, 0, 0xfa, 0xff, 'h', 'e', 'l', 'l', 'o', 0x06, 0x2c, 0x02, 0x15 };
         n += put_chunk(png + n, "zTXt", z, sizeof z);
      }
      memcpy(png + n, img + at, img_len - at); n += img_len - at;
      at = idat_at(png, n);
      for (how = 0; how < 6; how++)
      {
         png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
         png_infop i = png_create_info_struct(p);
         static const char *hows[6] = { "no info callback", "a callback that starts nothing", "started after the IDAT header", "paused in the callback, then started",
            "no info callback, 16 bytes a call", "a callback that starts nothing, 16 bytes a call" };
         pr_events = 0; pr_ended = 0; pr_full = 0; pr_rowbytes = 0; pr_hash = 14695981039346656037ULL;
         un_mode = how == 3;
         printf("%s%s:\n", hows[how], ztxt ? ", after a zTXt" : "");
         if (setjmp(png_jmpbuf(p))) { printf("  failed after %d rows, ended %d\n", pr_events, pr_ended); png_destroy_read_struct(&p, &i, NULL); continue; }
         png_set_progressive_read_fn(p, NULL, how == 0 || how == 2 || how == 4 ? NULL : un_info_cb, pr_row_cb, pr_end_cb);
         if (how < 2) png_process_data(p, i, png, n);
         else if (how >= 4)
         {
            /* The IDAT data arrives over several calls: libpng warns about
               each piece after the first, stream or no stream. */
            for (k = 0; k < n; k += 16) png_process_data(p, i, png + k, n - k < 16 ? n - k : 16);
         }
         else
         {
            /* After a pause without save the bytes not used are fed again. */
            un_unused = 0;
            k = how == 2 ? at + 8 : n;
            png_process_data(p, i, png, k);
            png_read_update_info(p, i);
            if (how == 3) k = n - un_unused;
            png_process_data(p, i, png + k, n - k);
         }
         printf("  rows %d ended %d hash %016llx\n", pr_events, pr_ended, pr_hash);
         png_destroy_read_struct(&p, &i, NULL);
      }
   }
}

/* A pause with save in the info callback: the reader keeps the bytes it
   has not used, the image data among them, and reads them first at the
   next call, before any new bytes; calls with no new bytes follow once the
   input is all given. The 13 x 7 RGB image is given in one call, in 50 or
   in 100 byte pieces, or as the bytes up to the end of the first IDAT's
   header and then the rest. */
static int ps_pauses;
static void ps_info_cb(png_structp p, png_infop i)
{
   size_t unused;
   pr_info_cb(p, i);
   unused = png_process_data_pause(p, 1);
   ps_pauses++;
   printf("  paused with save, %zu unused\n", unused);
}

static void progressive_info_saves(void)
{
   static const size_t steps[] = { 0, 50, 100, 1 };
   unsigned s;
   SECTION("progressive reader: saved in the info callback");
   make_image(2, 8, 0, 0);
   for (s = 0; s < sizeof steps / sizeof steps[0]; s++)
   {
      png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop i = png_create_info_struct(p);
      size_t pos = 0, first = steps[s] == 1 ? idat_at(img, img_len) + 8 : 0;
      int calls = 0;
      printf("saved in the info callback, %s\n", steps[s] == 0 ? "one call" : steps[s] == 1 ? "IDAT header, then the rest" : steps[s] == 50 ? "50 byte pieces" : "100 byte pieces");
      pr_cfg = 0; pr_events = 0; pr_ended = 0; pr_hash = 14695981039346656037ULL; pr_rowbytes = 0;
      ps_pauses = 0;
      if (setjmp(png_jmpbuf(p))) { printf("  failed after %d rows\n", pr_events); png_destroy_read_struct(&p, &i, NULL); continue; }
      png_set_progressive_read_fn(p, NULL, ps_info_cb, pr_row_cb, pr_end_cb);
      while (!pr_ended && calls < 20)
      {
         size_t m = img_len - pos;
         if (steps[s] == 1) m = pos == 0 ? first : img_len - pos;
         else if (steps[s] && m > steps[s]) m = steps[s];
         calls++;
         png_process_data(p, i, img + pos, m);
         pos += m;
      }
      printf("  rows %d ended %d pauses %d calls %d hash %016llx\n", pr_events, pr_ended, ps_pauses, calls, pr_hash);
      if (!pr_ended || pr_events != img_h) printf("BROKEN-FIXTURE saved in the info callback step %zu\n", steps[s]);
      png_destroy_read_struct(&p, &i, NULL);
   }
}

/* The push reader checks palette indexes only when a transformation is set.
   The check runs only for a palette smaller than the bit depth allows:
   100 entries here, the largest index used 57. */
static void progressive_palette_max(void)
{
   int cfg, il;
   SECTION("progressive reader: palette max");
   for (il = 0; il < 2; il++)
   {
      png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop wi = png_create_info_struct(w);
      png_color pal[100];
      png_byte rows[7][13];
      png_bytep ptrs[7];
      int x, y, pass;
      for (x = 0; x < 100; x++) { pal[x].red = (png_byte)x; pal[x].green = (png_byte)(2 * x); pal[x].blue = (png_byte)(255 - x); }
      for (y = 0; y < 7; y++) { for (x = 0; x < 13; x++) rows[y][x] = (png_byte)((x * (y + 1) * 3) % 58); ptrs[y] = rows[y]; }
      img_len = 0;
      if (setjmp(png_jmpbuf(w))) { png_destroy_write_struct(&w, &wi); continue; }
      png_set_write_fn(w, NULL, img_write, mem_flush);
      png_set_IHDR(w, wi, 13, 7, 8, PNG_COLOR_TYPE_PALETTE, il ? PNG_INTERLACE_ADAM7 : 0, 0, 0);
      png_set_PLTE(w, wi, pal, 100);
      png_write_info(w, wi);
      if (il) png_set_interlace_handling(w);
      for (pass = 0; pass < (il ? 7 : 1); pass++) for (y = 0; y < 7; y++) png_write_row(w, ptrs[y]);
      png_write_end(w, wi);
      png_destroy_write_struct(&w, &wi);
      for (cfg = 0; cfg < 2; cfg++)
      {
         png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
         png_infop i = png_create_info_struct(p);
         pr_cfg = cfg; pr_events = 0; pr_ended = 0;
         if (setjmp(png_jmpbuf(p))) { printf("  failed\n"); png_destroy_read_struct(&p, &i, NULL); continue; }
         png_set_progressive_read_fn(p, NULL, pr_info_cb, pr_row_cb, pr_end_cb);
         png_process_data(p, i, img, img_len);
         printf("%s config %d: rows %d ended %d palette max %d\n", il ? "interlaced" : "plain", cfg, pr_events, pr_ended, png_get_palette_max(p, i));
         png_destroy_read_struct(&p, &i, NULL);
      }
   }
}

/* png_set_shift on an unexpanded palette image: png_read_update_info shifts
   the palette's entries by the sBIT chunk's bits for each channel (not by
   the bits png_set_shift was given), and png_get_PLTE returns them. Each
   channel has its own sBIT, so a channel's entries shifted by another's
   bits show. */
static void palette_sbit_shift(void)
{
   static const png_byte sbits[4][3] = { { 5, 6, 7 }, { 8, 1, 3 }, { 7, 2, 8 }, { 4, 4, 4 } };
   int k;
   for (k = 0; k < 4; k++)
   {
      png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop wi = png_create_info_struct(w);
      png_structp r;
      png_infop ri;
      png_color pal[16];
      png_color_8 sb, sh;
      png_colorp got = NULL;
      png_byte rows[2][4] = { { 0, 1, 2, 3 }, { 12, 13, 14, 15 } };
      png_bytep ptrs[2] = { rows[0], rows[1] };
      png_byte out[2][4];
      png_bytep optrs[2] = { out[0], out[1] };
      int x, n = 0;
      for (x = 0; x < 16; x++) { pal[x].red = (png_byte)(x * 17); pal[x].green = (png_byte)(255 - x * 13); pal[x].blue = (png_byte)(x * 29 + 3); }
      memset(&sb, 0, sizeof sb); sb.red = sbits[k][0]; sb.green = sbits[k][1]; sb.blue = sbits[k][2];
      img_len = 0;
      if (setjmp(png_jmpbuf(w))) { printf("palette sBIT shift %d: write failed\n", k); png_destroy_write_struct(&w, &wi); continue; }
      png_set_write_fn(w, NULL, img_write, mem_flush);
      png_set_IHDR(w, wi, 4, 2, 8, PNG_COLOR_TYPE_PALETTE, 0, 0, 0);
      png_set_PLTE(w, wi, pal, 16);
      png_set_sBIT(w, wi, &sb);
      png_write_info(w, wi);
      png_write_image(w, ptrs);
      png_write_end(w, wi);
      png_destroy_write_struct(&w, &wi);
      r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      ri = png_create_info_struct(r);
      img_pos = 0;
      if (setjmp(png_jmpbuf(r))) { printf("palette sBIT shift %d: read failed\n", k); png_destroy_read_struct(&r, &ri, NULL); continue; }
      png_set_read_fn(r, NULL, img_read);
      png_read_info(r, ri);
      memset(&sh, 0, sizeof sh); sh.red = sh.green = sh.blue = 2;
      png_set_shift(r, &sh);
      png_read_update_info(r, ri);
      png_get_PLTE(r, ri, &got, &n);
      printf("palette sBIT shift r %u g %u b %u: n %d", sbits[k][0], sbits[k][1], sbits[k][2], n);
      for (x = 0; got && x < n; x++) printf(" %u,%u,%u", got[x].red, got[x].green, got[x].blue);
      png_read_image(r, optrs);
      printf("; rows %u %u %u %u %u %u %u %u\n", out[0][0], out[0][1], out[0][2], out[0][3], out[1][0], out[1][1], out[1][2], out[1][3]);
      png_read_end(r, ri);
      png_destroy_read_struct(&r, &ri, NULL);
   }
}

/* A palette image's tRNS decides the alpha handling (png_init_palette_
   transformations): a partial alpha only in the last tRNS entry keeps
   PNG_ALPHA_BROKEN's alpha encoding; a binary tRNS drops it; and with
   png_set_strip_alpha the tRNS goes. Each prints the expanded rows. */
static void palette_trns_alpha(void)
{
   static const png_byte trans[4][3] = { { 255, 0, 128 }, { 255, 0, 255 }, { 128, 255, 255 }, { 255, 255, 255 } };
   int k, mode;
   for (k = 0; k < 4; k++) for (mode = 0; mode < 3; mode++)
   {
      png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop wi = png_create_info_struct(w);
      png_structp r;
      png_infop ri;
      png_color pal[3] = { { 200, 100, 50 }, { 10, 20, 30 }, { 90, 180, 240 } };
      png_byte rows[2][3] = { { 0, 1, 2 }, { 2, 1, 0 } };
      png_bytep ptrs[2] = { rows[0], rows[1] };
      png_byte out[2][16];
      png_bytep optrs[2] = { out[0], out[1] };
      size_t rb, x;
      img_len = 0;
      if (setjmp(png_jmpbuf(w))) { printf("palette tRNS alpha %d %d: write failed\n", k, mode); png_destroy_write_struct(&w, &wi); continue; }
      png_set_write_fn(w, NULL, img_write, mem_flush);
      png_set_IHDR(w, wi, 3, 2, 8, PNG_COLOR_TYPE_PALETTE, 0, 0, 0);
      png_set_PLTE(w, wi, pal, 3);
      png_set_tRNS(w, wi, trans[k], 3, NULL);
      png_write_info(w, wi);
      png_write_image(w, ptrs);
      png_write_end(w, wi);
      png_destroy_write_struct(&w, &wi);
      r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      ri = png_create_info_struct(r);
      img_pos = 0;
      memset(out, 0, sizeof out);
      if (setjmp(png_jmpbuf(r))) { printf("palette tRNS alpha %d %d: read failed\n", k, mode); png_destroy_read_struct(&r, &ri, NULL); continue; }
      png_set_read_fn(r, NULL, img_read);
      png_read_info(r, ri);
      png_set_expand(r);
      if (mode == 0) png_set_alpha_mode(r, PNG_ALPHA_BROKEN, 2.2);
      else if (mode == 1) png_set_strip_alpha(r);
      else { png_set_strip_alpha(r); png_set_alpha_mode(r, PNG_ALPHA_BROKEN, 2.2); }
      png_read_update_info(r, ri);
      rb = png_get_rowbytes(r, ri);
      png_read_image(r, optrs);
      printf("palette tRNS alpha %u,%u,%u mode %d: channels %u rowbytes %zu rows", trans[k][0], trans[k][1], trans[k][2], mode, png_get_channels(r, ri), rb);
      for (x = 0; x < rb && x < 16; x++) printf(" %u", out[0][x]);
      printf(" /");
      for (x = 0; x < rb && x < 16; x++) printf(" %u", out[1][x]);
      printf("\n");
      png_read_end(r, ri);
      png_destroy_read_struct(&r, &ri, NULL);
   }
}

/* The gray background choices of png_init_read_transformations: a gray
   and alpha image composed with png_set_gray_to_rgb over a background
   whose red, green and blue are equal but differ from its gray (libpng
   takes the gray from red); and a 2 bit gray image with tRNS expanded
   with png_set_expand_gray_1_2_4_to_8 (PNG_EXPAND without
   PNG_EXPAND_tRNS) over an expanded background. Each prints the rows. */
static void gray_background_choices(void)
{
   int k;
   for (k = 0; k < 4; k++)
   {
      png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop wi = png_create_info_struct(w);
      png_structp r;
      png_infop ri;
      png_byte rows[2][8] = { { 0, 0, 90, 128, 200, 255, 30, 10 }, { 255, 64, 1, 0, 128, 128, 7, 255 } };
      png_bytep ptrs[2] = { rows[0], rows[1] };
      png_byte out[2][32];
      png_bytep optrs[2] = { out[0], out[1] };
      png_color_16 bg, t;
      size_t rb, x;
      int ga = k < 2;
      if (!ga) { rows[0][0] = 0x1b; rows[1][0] = 0xe4; }
      img_len = 0;
      if (setjmp(png_jmpbuf(w))) { printf("gray background %d: write failed\n", k); png_destroy_write_struct(&w, &wi); continue; }
      png_set_write_fn(w, NULL, img_write, mem_flush);
      if (ga) png_set_IHDR(w, wi, 4, 2, 8, PNG_COLOR_TYPE_GRAY_ALPHA, 0, 0, 0);
      else
      {
         png_set_IHDR(w, wi, 4, 2, 2, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
         memset(&t, 0, sizeof t); t.gray = 2;
         png_set_tRNS(w, wi, NULL, 0, &t);
      }
      png_write_info(w, wi);
      png_write_image(w, ptrs);
      png_write_end(w, wi);
      png_destroy_write_struct(&w, &wi);
      r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      ri = png_create_info_struct(r);
      img_pos = 0;
      memset(out, 0, sizeof out);
      if (setjmp(png_jmpbuf(r))) { printf("gray background %d: read failed\n", k); png_destroy_read_struct(&r, &ri, NULL); continue; }
      png_set_read_fn(r, NULL, img_read);
      png_read_info(r, ri);
      memset(&bg, 0, sizeof bg);
      if (ga) { bg.red = bg.green = bg.blue = 100; bg.gray = 7; png_set_gray_to_rgb(r); png_set_background(r, &bg, PNG_BACKGROUND_GAMMA_SCREEN, 0, 1.0); }
      else { bg.gray = 1; png_set_expand_gray_1_2_4_to_8(r); png_set_background(r, &bg, PNG_BACKGROUND_GAMMA_FILE, 1, 1.0); }
      if (k == 1 || k == 3) png_set_gamma(r, 2.2, 0.45455);
      png_read_update_info(r, ri);
      rb = png_get_rowbytes(r, ri);
      png_read_image(r, optrs);
      printf("gray background %d: channels %u rowbytes %zu rows", k, png_get_channels(r, ri), rb);
      for (x = 0; x < rb && x < 32; x++) printf(" %u", out[0][x]);
      printf(" /");
      for (x = 0; x < rb && x < 32; x++) printf(" %u", out[1][x]);
      printf("\n");
      png_read_end(r, ri);
      png_destroy_read_struct(&r, &ri, NULL);
   }
}

/* png_set_keep_unknown_chunks' list merge (theorem KM1): names added, set
   again, repeated within one call, set to the default in place (removed),
   and the handled list (a count of -1) set and removed. After each call,
   the setting png_handle_as_unknown reports for each name. */
static void keep_list_merge(void)
{
   static const char *probe[9] = { "aaaa", "bbbb", "cccc", "dddd", "eeee", "bKGD", "tEXt", "zTXt", "IDAT" };
   static const struct { int keep, num; const char *list; } steps[9] = {
      { PNG_HANDLE_CHUNK_ALWAYS, 3, "aaaa\0bbbb\0cccc\0" },
      { PNG_HANDLE_CHUNK_NEVER, 3, "bbbb\0dddd\0bbbb\0" },
      { PNG_HANDLE_CHUNK_AS_DEFAULT, 2, "aaaa\0eeee\0" },
      { PNG_HANDLE_CHUNK_IF_SAFE, -1, NULL },
      { PNG_HANDLE_CHUNK_ALWAYS, 2, "tEXt\0eeee\0" },
      { PNG_HANDLE_CHUNK_AS_DEFAULT, -1, NULL },
      { PNG_HANDLE_CHUNK_AS_DEFAULT, 3, "bbbb\0cccc\0dddd\0" },
      { PNG_HANDLE_CHUNK_NEVER, 1, "aaaa\0" },
      { PNG_HANDLE_CHUNK_AS_DEFAULT, 0, NULL }
   };
   png_structp p;
   int s, i;
   SECTION("keep list merge");
   p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
   if (p == NULL) { printf("no struct\n"); return; }
   for (s = 0; s < 9; s++) {
      png_set_keep_unknown_chunks(p, steps[s].keep, (png_const_bytep)steps[s].list, steps[s].num);
      printf("step %d (keep %d, %d):", s, steps[s].keep, steps[s].num);
      for (i = 0; i < 9; i++)
         printf(" %s=%d", probe[i], png_handle_as_unknown(p, (png_const_bytep)probe[i]));
      printf("\n");
   }
   png_destroy_read_struct(&p, NULL, NULL);
}

/* A palette image with tRNS read with png_set_invert_alpha over an
   expanded background, expanded with png_set_expand_gray_1_2_4_to_8
   (PNG_EXPAND without PNG_EXPAND_tRNS): png_init_palette_transformations
   inverts the tRNS alphas in place before the palette is composed, and
   png_get_tRNS returns them. Prints the tRNS and the rows. */
static void palette_invert_trns(void)
{
   int k;
   for (k = 0; k < 2; k++)
   {
      png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop wi = png_create_info_struct(w);
      png_structp r;
      png_infop ri;
      png_color pal[3] = { { 200, 100, 50 }, { 10, 20, 30 }, { 90, 180, 240 } };
      png_byte trans[3] = { 255, 0, 128 };
      png_byte rows[2][3] = { { 0, 1, 2 }, { 2, 1, 0 } };
      png_bytep ptrs[2] = { rows[0], rows[1] };
      png_byte out[2][16];
      png_bytep optrs[2] = { out[0], out[1] };
      png_color_16 bg;
      png_bytep got = NULL;
      int n = 0;
      size_t rb, x;
      img_len = 0;
      if (setjmp(png_jmpbuf(w))) { printf("palette invert tRNS %d: write failed\n", k); png_destroy_write_struct(&w, &wi); continue; }
      png_set_write_fn(w, NULL, img_write, mem_flush);
      png_set_IHDR(w, wi, 3, 2, 8, PNG_COLOR_TYPE_PALETTE, 0, 0, 0);
      png_set_PLTE(w, wi, pal, 3);
      png_set_tRNS(w, wi, trans, 3, NULL);
      png_write_info(w, wi);
      png_write_image(w, ptrs);
      png_write_end(w, wi);
      png_destroy_write_struct(&w, &wi);
      r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      ri = png_create_info_struct(r);
      img_pos = 0;
      memset(out, 0, sizeof out);
      if (setjmp(png_jmpbuf(r))) { printf("palette invert tRNS %d: read failed\n", k); png_destroy_read_struct(&r, &ri, NULL); continue; }
      png_set_read_fn(r, NULL, img_read);
      png_read_info(r, ri);
      memset(&bg, 0, sizeof bg); bg.index = 2;
      png_set_expand_gray_1_2_4_to_8(r);
      png_set_invert_alpha(r);
      png_set_background(r, &bg, PNG_BACKGROUND_GAMMA_FILE, 1, 1.0);
      if (k == 1) png_set_gamma(r, 2.2, 0.45455);
      png_read_update_info(r, ri);
      png_get_tRNS(r, ri, &got, &n, NULL);
      rb = png_get_rowbytes(r, ri);
      png_read_image(r, optrs);
      printf("palette invert tRNS %d: tRNS %d", k, n);
      for (x = 0; got && (int)x < n; x++) printf(" %u", got[x]);
      printf(" channels %u rows", png_get_channels(r, ri));
      for (x = 0; x < rb && x < 16; x++) printf(" %u", out[0][x]);
      printf(" /");
      for (x = 0; x < rb && x < 16; x++) printf(" %u", out[1][x]);
      printf("\n");
      png_read_end(r, ri);
      png_destroy_read_struct(&r, &ri, NULL);
   }
}

/* Allocations libpng makes with png_malloc_warn, refused by the hook: the
   "Out of memory" warning, then the site's own message. */
static int refuse_all;
static size_t refuse_size;
static png_voidp refusing_malloc(png_structp p, png_alloc_size_t n)
{
   (void)p;
   if (refuse_all || n == refuse_size) return NULL;
   return malloc(n);
}
static void plain_free(png_structp p, png_voidp b) { (void)p; free(b); }

/* png_decompress_chunk's room and verdicts, through zTXt and compressed
   iTXt: a 1 x 1 RGB image with a zTXt "K" of 300 'a's (overhead 4: the
   keyword, its NUL, the method byte and the text's NUL) and an iTXt "L" of
   300 'b's (overhead 7), read under chunk memory limits on both sides of
   304 and 307, and the same with 3000 bytes each (3004 and 3007), which
   take several 1024 byte windows; then hand-made chunks with a good stream, bytes after the
   stream, a bad checksum, a stream with no end and an empty text. Each
   read runs to the image's end and prints the texts it kept; one that does
   not finish prints a BROKEN-FIXTURE line. */
static void decompress_read(const char *label, size_t limit)
{
   static unsigned char row[3];
   png_bytep rows[1] = { row };
   png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   volatile int finished = 0;
   printf("%s, limit %zu\n", label, limit);
   memcpy(mem, img, img_len); mem_len = img_len; mem_pos = 0;
   png_set_read_fn(p, NULL, mem_read);
   if (limit) png_set_chunk_malloc_max(p, limit);
   if (setjmp(png_jmpbuf(p)) == 0)
   {
      png_textp t = NULL;
      int n, k;
      png_read_info(p, i);
      png_read_image(p, rows);
      png_read_end(p, i);
      finished = 1;
      n = png_get_text(p, i, &t, NULL);
      for (k = 0; k < n; k++)
      {
         size_t len = strlen(t[k].text);
         printf("  text '%s' compression %d length %zu first %d last %d\n", t[k].key, t[k].compression, len,
                len ? t[k].text[0] : -1, len ? t[k].text[len - 1] : -1);
      }
      printf("  %d texts\n", n);
   }
   png_destroy_read_struct(&p, &i, NULL);
   if (!finished) printf("BROKEN-FIXTURE decompress %s limit %zu\n", label, limit);
}

static void decompress_verdicts(void)
{
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   static const unsigned char rgb[13] = { 0, 0, 0, 1, 0, 0, 0, 1, 8, 2, 0, 0, 0 };
   static const unsigned char z4[15] = { 0x78, 0x01, 0x01, 0x04, 0x00, 0xfb, 0xff, 0, 0, 0, 0, 0x00, 0x04, 0x00, 0x01 };
   /* A stored zlib stream of "hello", and of nothing. */
   static const unsigned char hello[16] = { 0x78, 0x01, 0x01, 5, 0, 0xfa, 0xff, 'h', 'e', 'l', 'l', 'o', 0x06, 0x2c, 0x02, 0x15 };
   static const unsigned char empty[11] = { 0x78, 0x01, 0x01, 0, 0, 0xff, 0xff, 0, 0, 0, 1 };
   /* Each text size, then its limits; texts over 1024 bytes take several
      windows of the inflate loop, whose budget the limit bounds. */
   static const struct { size_t size, limits[10]; } sizes[2] = {
      { 300, { 0, 40, 302, 303, 304, 305, 306, 307, 308, 1000 } },
      { 3000, { 0, 1500, 3002, 3003, 3004, 3005, 3006, 3007, 3008, 10000 } }
   };
   static const char *kinds[5] = { "a good stream", "3 bytes after the stream", "a bad checksum", "a stream with no end", "an empty text" };
   static char a[3001], b[3001];
   png_structp w;
   png_infop wi;
   png_text t[2];
   unsigned k, form, s;
   SECTION("decompress verdicts");
   for (s = 0; s < 2; s++)
   {
      char label[64];
      memset(a, 'a', sizes[s].size); memset(b, 'b', sizes[s].size);
      a[sizes[s].size] = 0; b[sizes[s].size] = 0;
      memset(t, 0, sizeof t);
      t[0].compression = PNG_TEXT_COMPRESSION_zTXt; t[0].key = (png_charp)"K"; t[0].text = a; t[0].text_length = sizes[s].size;
      t[1].compression = PNG_ITXT_COMPRESSION_zTXt; t[1].key = (png_charp)"L"; t[1].text = b; t[1].lang = (png_charp)""; t[1].lang_key = (png_charp)"";
      w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      wi = png_create_info_struct(w);
      img_len = 0;
      if (setjmp(png_jmpbuf(w)) == 0)
      {
         png_byte row[3] = { 1, 2, 3 };
         png_set_write_fn(w, NULL, img_write, mem_flush);
         png_set_IHDR(w, wi, 1, 1, 8, PNG_COLOR_TYPE_RGB, 0, 0, 0);
         png_set_text(w, wi, t, 2);
         png_write_info(w, wi);
         png_write_row(w, row);
         png_write_end(w, wi);
      }
      png_destroy_write_struct(&w, &wi);
      snprintf(label, sizeof label, "%zu byte zTXt and iTXt", sizes[s].size);
      for (k = 0; k < 10; k++) decompress_read(label, sizes[s].limits[k]);
   }
   for (form = 0; form < 2; form++)
   {
      for (k = 0; k < 5; k++)
      {
         unsigned char data[64];
         size_t n = 0;
         char label[96];
         data[n++] = 'k'; data[n++] = 0;
         if (form) { data[n++] = 1; data[n++] = 0; data[n++] = 0; data[n++] = 0; }
         else data[n++] = 0;
         if (k == 4) { memcpy(data + n, empty, sizeof empty); n += sizeof empty; }
         else
         {
            memcpy(data + n, hello, sizeof hello); n += sizeof hello;
            if (k == 1) { memcpy(data + n, "xyz", 3); n += 3; }
            if (k == 2) data[n - 1] ^= 1;
            if (k == 3) n -= 4;
         }
         memcpy(img, sig, 8); img_len = 8;
         img_len += put_chunk(img + img_len, "IHDR", rgb, 13);
         img_len += put_chunk(img + img_len, form ? "iTXt" : "zTXt", data, n);
         img_len += put_chunk(img + img_len, "IDAT", z4, sizeof z4);
         img_len += put_chunk(img + img_len, "IEND", z4, 0);
         snprintf(label, sizeof label, "%s, %s", form ? "iTXt" : "zTXt", kinds[k]);
         decompress_read(label, 0);
      }
   }
}

/* The iCCP reader with hooks that refuse a block: one of 1024 bytes (libpng
   reads the compressed profile through a buffer on its stack), and the
   block of the profile's name, which the reader allocates without a
   warning and reports as "out of memory". */
static void iccp_reader_refusals(void)
{
   static const char key[] = "a profile with a thirty-seven b name";
   static const char *what[3] = { "no refusal", "1024-byte blocks refused", "the name's block refused" };
   png_byte profile[600], row[3] = { 1, 2, 3 };
   png_bytep rows[1];
   png_structp w;
   png_infop wi;
   int k;
   SECTION("iCCP reader with refused blocks");
   /* 600 bytes, no tags, a body that does not compress away: the chunk
      must hold more than the 81 bytes the reader reads with the keyword
      and the 11 it then wants. */
   for (k = 0; k < (int)sizeof profile; k++) profile[k] = (png_byte)(k * 131 + (k >> 3));
   memset(profile, 0, 132);
   profile[2] = 0x02; profile[3] = 0x58;
   memcpy(profile + 12, "mntr", 4); memcpy(profile + 16, "RGB ", 4);
   memcpy(profile + 20, "XYZ ", 4); memcpy(profile + 36, "acsp", 4);
   w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   wi = png_create_info_struct(w);
   img_len = 0;
   if (setjmp(png_jmpbuf(w)) == 0)
   {
      png_set_write_fn(w, NULL, img_write, mem_flush);
      png_set_IHDR(w, wi, 1, 1, 8, PNG_COLOR_TYPE_RGB, 0, 0, 0);
      png_set_iCCP(w, wi, key, 0, profile, sizeof profile);
      png_write_info(w, wi);
      rows[0] = row; png_write_rows(w, rows, 1);
      png_write_end(w, wi);
   }
   png_destroy_write_struct(&w, &wi);
   for (k = 0; k < 3; k++)
   {
      png_structp r = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, NULL, refusing_malloc, plain_free);
      png_infop ri = png_create_info_struct(r);
      png_charp name = NULL;
      png_bytep prof = NULL;
      png_uint_32 len = 0;
      int comp = 0;
      printf("%s:\n", what[k]);
      img_pos = 0;
      if (setjmp(png_jmpbuf(r)) == 0)
      {
         png_set_read_fn(r, NULL, img_read);
         refuse_size = k == 1 ? 1024 : k == 2 ? sizeof key : 0;
         png_read_info(r, ri);
         refuse_size = 0;
         if (png_get_iCCP(r, ri, &name, &comp, &prof, &len))
            printf("  iCCP '%s', %u bytes, first byte %u\n", name, (unsigned)len, prof ? prof[0] : 0);
         else
            printf("  no iCCP\n");
      }
      refuse_size = 0;
      png_destroy_read_struct(&r, &ri, NULL);
   }
}

/* The malloc family on a struct with hooks: a refusal is a warning for
   png_malloc_warn and an error for png_malloc and png_calloc, the _default
   forms bypass the hooks, and png_calloc zeroes. */
static void malloc_family_with_hooks(void)
{
   png_structp p = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, NULL, refusing_malloc, plain_free);
   png_bytep c;
   void *a;
   int k, zero = 1;
   SECTION("malloc family with hooks");
   refuse_size = 4096;
   a = png_malloc_warn(p, 4096);
   printf("png_malloc_warn refused: %s\n", a ? "a block" : "NULL");
   a = png_malloc_default(p, 4096);
   printf("png_malloc_default past a refusing hook: %s\n", a ? "a block" : "NULL");
   png_free_default(p, a);
   if (setjmp(png_jmpbuf(p)) == 0) { (void)png_malloc(p, 4096); printf("png_malloc refused: returned\n"); }
   refuse_size = 12345;
   if (setjmp(png_jmpbuf(p)) == 0) { (void)png_calloc(p, 12345); printf("png_calloc refused: returned\n"); }
   refuse_size = 0;
   c = png_calloc(p, 48);
   for (k = 0; k < 48; k++) zero &= c[k] == 0;
   printf("png_calloc zeroes: %d\n", zero);
   png_free(p, c);
   png_destroy_read_struct(&p, NULL, NULL);
}

/* The row and pass the read and write status callbacks are given, for an
   interlaced image, with and without interlace handling. */
static void status_rows(png_structp p, png_uint_32 row, int pass) { (void)p; printf("  status row %u pass %d\n", (unsigned)row, pass); }
static void status_callbacks(void)
{
   png_byte rows[7][5];
   png_bytep ptrs[7];
   int y, mode;
   png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop wi = png_create_info_struct(w);
   SECTION("status callbacks");
   for (y = 0; y < 7; y++) { ptrs[y] = rows[y]; memset(rows[y], y * 30, 5); }
   img_len = 0;
   printf("write:\n");
   if (setjmp(png_jmpbuf(w)) == 0)
   {
      png_set_write_fn(w, NULL, img_write, mem_flush);
      png_set_write_status_fn(w, status_rows);
      png_set_IHDR(w, wi, 5, 7, 8, PNG_COLOR_TYPE_GRAY, PNG_INTERLACE_ADAM7, 0, 0);
      png_write_info(w, wi);
      png_write_image(w, ptrs);
      png_write_end(w, wi);
   }
   png_destroy_write_struct(&w, &wi);
   for (mode = 0; mode < 2; mode++)
   {
      png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop ri = png_create_info_struct(r);
      int passes, ps;
      printf("read, %s:\n", mode ? "no interlace handling" : "interlace handling");
      img_pos = 0;
      if (setjmp(png_jmpbuf(r)) == 0)
      {
         png_set_read_fn(r, NULL, img_read);
         png_set_read_status_fn(r, status_rows);
         png_read_info(r, ri);
         passes = mode ? 7 : png_set_interlace_handling(r);
         png_read_update_info(r, ri);
         for (ps = 0; ps < passes; ps++) for (y = 0; y < 7; y++) png_read_row(r, rows[y], NULL);
         png_read_end(r, NULL);
      }
      png_destroy_read_struct(&r, &ri, NULL);
   }
}

/* png_start_read_image after png_read_info, then again, then
   png_read_update_info: the duplicate call is an application error. */
static void start_read_image(void)
{
   png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop ri = png_create_info_struct(r);
   SECTION("png_start_read_image");
   img_pos = 0;
   if (setjmp(png_jmpbuf(r)) == 0)
   {
      png_set_read_fn(r, NULL, img_read);
      png_read_info(r, ri);
      png_start_read_image(r);
      printf("first call returned, rowbytes %zu\n", png_get_rowbytes(r, ri));
      png_start_read_image(r);
      printf("second call returned\n");
      png_read_update_info(r, ri);
      printf("png_read_update_info returned\n");
   }
   else
      printf("jumped\n");
   png_destroy_read_struct(&r, &ri, NULL);
}

/* png_rtran_ok's refusals: a read transform after png_read_update_info or
   png_start_read_image, and png_set_rgb_to_gray (which needs the header)
   before png_read_info. Each is an application error. */
static void rtran_refusal_case(int which)
{
   png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop ri = png_create_info_struct(r);
   static const char *names[4] = {
      "png_set_gamma after png_read_update_info",
      "png_set_strip_alpha after png_start_read_image",
      "png_set_rgb_to_gray before png_read_info",
      "png_set_gamma before png_read_info"
   };
   printf("rtran: %s\n", names[which]);
   img_pos = 0;
   if (setjmp(png_jmpbuf(r)) == 0)
   {
      png_set_read_fn(r, NULL, img_read);
      if (which < 2)
      {
         png_read_info(r, ri);
         if (which == 0) png_read_update_info(r, ri); else png_start_read_image(r);
      }
      if (which == 0 || which == 3) png_set_gamma(r, 2.2, 0.45455);
      else if (which == 1) png_set_strip_alpha(r);
      else png_set_rgb_to_gray(r, 1, -1.0, -1.0);
      printf("  returned\n");
   }
   else
      printf("  jumped\n");
   png_destroy_read_struct(&r, &ri, NULL);
}

static void rtran_refusals(void)
{
   int k;
   SECTION("png_rtran_ok");
   for (k = 0; k < 4; k++)
      rtran_refusal_case(k);
}

static void malloc_warn_sites(void)
{
   png_byte exif[4] = { 'M', 'M', 0, 42 };
   png_uint_16 hist[4] = { 1, 2, 3, 4 };
   png_color pal[4] = { { 1, 2, 3 }, { 4, 5, 6 }, { 7, 8, 9 }, { 10, 11, 12 } };
   png_charp params[2] = { (png_charp)"1", (png_charp)"2" };
   static const char *what[7] = { "eXIf", "hIST", "sCAL, all", "sCAL, the height", "pCAL, all", "pCAL, the units", "pCAL, the table" };
   static const size_t sizes[7] = { 0, 0, 0, 5, 0, 9, 3 * sizeof (png_charp) };
   int k;
   SECTION("png_malloc_warn sites refused");
   for (k = 0; k < 7; k++)
   {
      png_structp w = png_create_write_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, NULL, refusing_malloc, plain_free);
      png_infop wi = png_create_info_struct(w);
      printf("%s:\n", what[k]);
      if (setjmp(png_jmpbuf(w)) == 0)
      {
         png_set_IHDR(w, wi, 1, 1, 8, PNG_COLOR_TYPE_PALETTE, 0, 0, 0);
         png_set_PLTE(w, wi, pal, 4);
         refuse_all = sizes[k] == 0; refuse_size = sizes[k];
         switch (k)
         {
            case 0: png_set_eXIf_1(w, wi, 4, exif); break;
            case 1: png_set_hIST(w, wi, hist); break;
            case 2: case 3: png_set_sCAL_s(w, wi, 1, "1.5", "2.25"); break;
            default: png_set_pCAL(w, wi, "purpose", 0, 10, 0, 2, "unitsxyz", params); break;
         }
         refuse_all = 0; refuse_size = 0;
         printf("  returned; valid %x\n", png_get_valid(w, wi, PNG_INFO_eXIf | PNG_INFO_hIST | PNG_INFO_sCAL | PNG_INFO_pCAL));
      }
      refuse_all = 0; refuse_size = 0;
      png_destroy_write_struct(&w, &wi);
   }
   /* The reader: the entries of an sPLT chunk (7 of 10 bytes) and the data of
      a 77-byte unknown chunk the application keeps; with the latter refused,
      the sPLT entries and the sCAL numbers it reads. */
   {
      png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop wi = png_create_info_struct(w);
      png_sPLT_entry entries[7];
      png_sPLT_t splt;
      png_unknown_chunk unk;
      png_byte data[77], row[1] = { 0 };
      png_bytep rows[1];
      int i;
      for (i = 0; i < 7; i++) { entries[i].red = entries[i].green = entries[i].blue = entries[i].alpha = (png_uint_16)i; entries[i].frequency = (png_uint_16)(i + 1); }
      memset(&splt, 0, sizeof splt); splt.name = (png_charp)"pal"; splt.depth = 8; splt.entries = entries; splt.nentries = 7;
      for (i = 0; i < 77; i++) data[i] = (png_byte)i;
      memset(&unk, 0, sizeof unk); memcpy(unk.name, "unKn", 5); unk.data = data; unk.size = 77; unk.location = PNG_HAVE_IHDR;
      img_len = 0;
      if (setjmp(png_jmpbuf(w)) == 0)
      {
         png_set_write_fn(w, NULL, img_write, mem_flush);
         png_set_IHDR(w, wi, 1, 1, 8, 0, 0, 0, 0);
         png_set_sPLT(w, wi, &splt, 1);
         png_set_sCAL_s(w, wi, PNG_SCALE_RADIAN, "0.125", "64e-1");
         png_set_keep_unknown_chunks(w, PNG_HANDLE_CHUNK_ALWAYS, NULL, 0);
         png_set_unknown_chunks(w, wi, &unk, 1);
         png_write_info(w, wi);
         rows[0] = row; png_write_rows(w, rows, 1);
         png_write_end(w, wi);
      }
      png_destroy_write_struct(&w, &wi);
      for (k = 0; k < 2; k++)
      {
         png_structp r = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, NULL, refusing_malloc, plain_free);
         png_infop ri = png_create_info_struct(r);
         png_sPLT_tp got; png_unknown_chunkp ugot;
         printf("read, %s refused:\n", k ? "the unknown chunk's data" : "the sPLT entries");
         memcpy(mem, img, img_len); mem_len = img_len; mem_pos = 0;
         if (setjmp(png_jmpbuf(r)) == 0)
         {
            png_set_read_fn(r, NULL, mem_read);
            png_set_keep_unknown_chunks(r, PNG_HANDLE_CHUNK_ALWAYS, NULL, 0);
            refuse_size = k ? 77 : 7 * sizeof (png_sPLT_entry);
            png_read_info(r, ri);
            refuse_size = 0;
            printf("  sPLT %d unknown %d\n", png_get_sPLT(r, ri, &got), png_get_unknown_chunks(r, ri, &ugot));
            /* With the unknown chunk refused, the sPLT entries are read. */
            if (k == 1)
            {
               if (png_get_sPLT(r, ri, &got) != 1)
                  printf("BROKEN-FIXTURE sPLT entries\n");
               else
               {
                  int e;
                  printf("  %s depth %d:", got->name, got->depth);
                  for (e = 0; e < got->nentries; e++)
                     printf(" %u/%u/%u/%u/%u", got->entries[e].red, got->entries[e].green, got->entries[e].blue, got->entries[e].alpha, got->entries[e].frequency);
                  printf("\n");
               }
               /* The sCAL chunk's two numbers, cut out of the chunk. */
               {
                  int unit; png_charp sw, sh;
                  if (png_get_sCAL_s(r, ri, &unit, &sw, &sh) == 0)
                     printf("BROKEN-FIXTURE sCAL numbers\n");
                  else
                     printf("  sCAL unit %d width %s height %s\n", unit, sw, sh);
               }
            }
         }
         refuse_size = 0;
         png_destroy_read_struct(&r, &ri, NULL);
      }
   }
}

/* MNG intrapixel differencing (filter method 64), in a stream without a
   signature as MNG embeds it: written by png_write_row, undone by
   png_read_row. The progressive reader cannot read such a stream: with
   png_set_sig_bytes(8) it compares the signature it never read. */
static void intrapixel_rows(void)
{
   static const struct { int ct, depth; } kinds[4] = { { 2, 8 }, { 6, 8 }, { 2, 16 }, { 6, 16 } };
   int k, il;
   SECTION("MNG intrapixel differencing");
   for (k = 0; k < 4; k++)
      for (il = 0; il < 2; il++)
      {
         png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
         png_infop wi = png_create_info_struct(w);
         png_byte rows[5][5 * 8];
         int x, y, pass, passes = il ? 7 : 1;
         size_t rowbytes = (size_t)5 * (kinds[k].ct == 2 ? 3 : 4) * (kinds[k].depth / 8);
         for (y = 0; y < 5; y++) for (x = 0; x < 5 * 8; x++) rows[y][x] = (png_byte)(lcg() >> 7);
         mem_len = 0;
         printf("ct %d depth %d%s:\n", kinds[k].ct, kinds[k].depth, il ? " interlaced" : "");
         if (setjmp(png_jmpbuf(w)) == 0)
         {
            png_set_write_fn(w, NULL, mem_write, mem_flush);
            png_set_sig_bytes(w, 8);
            png_permit_mng_features(w, PNG_FLAG_MNG_FILTER_64);
            png_set_IHDR(w, wi, 5, 5, kinds[k].depth, kinds[k].ct, il ? PNG_INTERLACE_ADAM7 : 0, 0, PNG_INTRAPIXEL_DIFFERENCING);
            png_write_info(w, wi);
            if (il) png_set_interlace_handling(w);
            for (pass = 0; pass < passes; pass++) for (y = 0; y < 5; y++) png_write_row(w, rows[y]);
            png_write_end(w, wi);
            printf("  written: %zu bytes %016llx\n", mem_len, fnv64(mem, mem_len));
         }
         png_destroy_write_struct(&w, &wi);
         {
            png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
            png_infop ri = png_create_info_struct(r);
            png_byte got[5][5 * 8];
            int same = 1;
            memset(got, 0, sizeof got);
            mem_pos = 0;
            if (setjmp(png_jmpbuf(r)) == 0)
            {
               png_set_sig_bytes(r, 8);
               png_permit_mng_features(r, PNG_FLAG_MNG_FILTER_64);
               png_set_read_fn(r, NULL, mem_read);
               png_read_info(r, ri);
               if (il) png_set_interlace_handling(r);
               png_read_update_info(r, ri);
               for (pass = 0; pass < passes; pass++) for (y = 0; y < 5; y++) png_read_row(r, got[y], NULL);
               png_read_end(r, ri);
               for (y = 0; y < 5; y++) if (memcmp(got[y], rows[y], rowbytes) != 0) same = 0;
               printf("  read: the rows written %d, rows %016llx\n", same, fnv64(&got[0][0], sizeof got));
            }
            png_destroy_read_struct(&r, &ri, NULL);
         }
         /* The same stream behind a signature, read after 0 to 4 bytes the
            application checked: png_read_sig marks a signature it read from
            its first 3 bytes, and png_check_IHDR then refuses method 64. */
         if (k == 0 && il == 0 && mem_len + 8 <= sizeof mem)
         {
            static const png_byte sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
            static unsigned char saved[sizeof mem];
            size_t n = mem_len;
            int pre;
            memcpy(saved, mem, n);
            for (pre = 0; pre <= 4; pre++)
            {
               png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
               png_infop ri = png_create_info_struct(r);
               memcpy(mem, sig, 8); memcpy(mem + 8, saved, n); mem_len = n + 8; mem_pos = (size_t)pre;
               printf("  behind a signature, %d bytes checked:\n", pre);
               if (setjmp(png_jmpbuf(r)) == 0)
               {
                  png_set_sig_bytes(r, pre);
                  png_permit_mng_features(r, PNG_FLAG_MNG_FILTER_64);
                  png_set_read_fn(r, NULL, mem_read);
                  png_read_info(r, ri);
                  printf("    filter method %d\n", png_get_filter_type(r, ri));
               }
               png_destroy_read_struct(&r, &ri, NULL);
            }
            memcpy(mem, saved, n); mem_len = n;
         }
      }
}

/* png_progressive_combine_row given the row the row callback was handed,
   as old_row and new_row both. */
static unsigned long long alias_hash;
static int alias_rows;
static png_infop alias_info;
static void alias_info_cb(png_structp p, png_infop i)
{
   alias_info = i;
   if (pr_cfg) png_set_interlace_handling(p);
   png_read_update_info(p, i);
}

static void alias_row_cb2(png_structp p, png_bytep row, png_uint_32 n, int pass)
{
   size_t rb;
   (void)pass;
   if (row == NULL) return;
   rb = png_get_rowbytes(p, alias_info);
   png_progressive_combine_row(p, row, row);
   alias_rows++;
   alias_hash = alias_hash * 1099511628211ULL ^ fnv64(row, rb) ^ n;
}

static void combine_alias(void)
{
   int il;
   SECTION("progressive combine of the row itself");
   for (il = 0; il < 2; il++)
   {
      png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop ri = png_create_info_struct(r);
      make_image(2, 8, il, 0);
      pr_cfg = il; alias_rows = 0; alias_hash = 14695981039346656037ULL;
      if (setjmp(png_jmpbuf(r)) == 0)
      {
         png_set_progressive_read_fn(r, NULL, alias_info_cb, alias_row_cb2, NULL);
         png_process_data(r, ri, img, img_len);
         printf("%s: rows %d hash %016llx\n", il ? "interlaced" : "plain", alias_rows, alias_hash);
      }
      png_destroy_read_struct(&r, &ri, NULL);
   }
}

/* png_process_data given NULL with a length while it reads image data. */
static void progressive_null_data(void)
{
   png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop ri = png_create_info_struct(r);
   size_t at;
   SECTION("progressive reader: NULL data in IDAT");
   make_image(2, 8, 0, 0);
   at = idat_at(img, img_len);
   if (setjmp(png_jmpbuf(r)) == 0)
   {
      png_set_progressive_read_fn(r, NULL, NULL, NULL, NULL);
      png_process_data(r, ri, img, at + 8);
      png_process_data(r, ri, NULL, 5);
      printf("returned\n");
   }
   else printf("raised\n");
   png_destroy_read_struct(&r, &ri, NULL);
}

static void window_option(void)
{
   /* A 1 by 1 gray image whose zlib header names a window of 2^16. */
   static const unsigned char ihdr[13] = { 0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0 };
   static const unsigned char idat[10] = { 0x88, 0x1c, 0x63, 0x60, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01 };
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   unsigned char png[128]; size_t n = 0; int on;
   memcpy(png, sig, 8); n = 8;
   n += put_chunk(png + n, "IHDR", ihdr, 13);
   n += put_chunk(png + n, "IDAT", idat, sizeof idat);
   n += put_chunk(png + n, "IEND", NULL, 0);
   SECTION("the window option");
   for (on = 0; on < 3; on++)
   {
      png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop ri = png_create_info_struct(r);
      png_byte row[8];
      memcpy(mem, png, n); mem_len = n; mem_pos = 0;
      printf("maximum window %s:\n", on == 0 ? "unset" : on == 1 ? "on" : "off");
      if (setjmp(png_jmpbuf(r))) { png_destroy_read_struct(&r, &ri, NULL); continue; }
      if (on == 1) png_set_option(r, PNG_MAXIMUM_INFLATE_WINDOW, PNG_OPTION_ON);
      if (on == 2) png_set_option(r, PNG_MAXIMUM_INFLATE_WINDOW, PNG_OPTION_OFF);
      png_set_read_fn(r, NULL, mem_read);
      png_read_info(r, ri);
      png_read_row(r, row, NULL);
      printf("  row %u\n", row[0]);
      png_read_end(r, ri);
      png_destroy_read_struct(&r, &ri, NULL);
   }
}

/* oFFs and pCAL values of -2^31, which read as 0. */
static void signed_chunk_values(void)
{
   static const unsigned char ihdr[13] = { 0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0 };
   static const unsigned char idat[10] = { 0x78, 0x9c, 0x63, 0x60, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01 };
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   static const unsigned char offs[9] = { 0x80, 0, 0, 0, 0x80, 0, 0, 1, 1 };
   static const unsigned char pcal[17] = { 'p', 0, 0x80, 0, 0, 0, 0x80, 0, 0, 1, 0, 2, 'u', 0, '1', 0, '2' };
   unsigned char png[256]; size_t n;
   png_structp r; png_infop ri;
   png_int_32 x, y, x0, x1; int unit, type, nparams;
   png_charp purpose, units; png_charpp params;
   png_uint_32 w, h; png_byte *rows[1];
   png_structp wp; png_infop wi;
   SECTION("oFFs and pCAL at -2^31");
   memcpy(png, sig, 8); n = 8;
   n += put_chunk(png + n, "IHDR", ihdr, 13);
   n += put_chunk(png + n, "oFFs", offs, sizeof offs);
   n += put_chunk(png + n, "pCAL", pcal, sizeof pcal);
   n += put_chunk(png + n, "IDAT", idat, sizeof idat);
   n += put_chunk(png + n, "IEND", NULL, 0);
   r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   ri = png_create_info_struct(r);
   memcpy(mem, png, n); mem_len = n; mem_pos = 0;
   if (setjmp(png_jmpbuf(r))) { png_destroy_read_struct(&r, &ri, NULL); return; }
   png_set_read_fn(r, NULL, mem_read);
   png_read_info(r, ri);
   if (png_get_oFFs(r, ri, &x, &y, &unit)) printf("oFFs: %d %d unit %d\n", x, y, unit);
   printf("x offset pixels %d microns %d inches fixed %d\n", png_get_x_offset_pixels(r, ri), png_get_x_offset_microns(r, ri), (int)png_get_x_offset_inches_fixed(r, ri));
   printf("y offset pixels %d microns %d inches fixed %d\n", png_get_y_offset_pixels(r, ri), png_get_y_offset_microns(r, ri), (int)png_get_y_offset_inches_fixed(r, ri));
   if (png_get_pCAL(r, ri, &purpose, &x0, &x1, &type, &nparams, &units, &params)) printf("pCAL: %s %d %d type %d params %d\n", purpose, x0, x1, type, nparams);
   /* Written back as read. */
   wp = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   wi = png_create_info_struct(wp);
   if (setjmp(png_jmpbuf(wp)) == 0)
   {
      png_byte row[1] = { 0 };
      mem_len = 0;
      png_set_write_fn(wp, NULL, mem_write, mem_flush);
      png_get_IHDR(r, ri, &w, &h, NULL, NULL, NULL, NULL, NULL);
      png_set_IHDR(wp, wi, w, h, 8, 0, 0, 0, 0);
      png_set_oFFs(wp, wi, x, y, unit);
      png_set_pCAL(wp, wi, purpose, x0, x1, type, nparams, units, params);
      png_write_info(wp, wi);
      rows[0] = row; png_write_rows(wp, rows, 1);
      png_write_end(wp, wi);
      printf("written: %zu bytes %016llx\n", mem_len, fnv64(mem, mem_len));
   }
   png_destroy_write_struct(&wp, &wi);
   png_destroy_read_struct(&r, &ri, NULL);
}

static unsigned io_log[256][3]; static int io_n;
static png_structp io_png;
static void io_log_call(size_t len)
{ if (io_n < 256) { io_log[io_n][0] = png_get_io_state(io_png); io_log[io_n][1] = png_get_io_chunk_type(io_png); io_log[io_n][2] = (unsigned)len; io_n++; } }
static void io_write(png_structp p, png_bytep d, size_t n) { io_log_call(n); mem_write(p, d, n); }
static void io_read(png_structp p, png_bytep d, size_t n) { io_log_call(n); mem_read(p, d, n); }
static void io_print(const char *what)
{
   int k;
   printf("%s: %d calls\n", what, io_n);
   for (k = 0; k < io_n; k++) printf("  state %#x chunk %08x length %u\n", io_log[k][0], io_log[k][1], io_log[k][2]);
}

static void io_state_test(void)
{
   png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop wi = png_create_info_struct(w);
   png_byte row[4] = { 1, 2, 3, 4 };
   png_text t;
   SECTION("I/O state");
   printf("fresh: %#x %08x\n", png_get_io_state(w), png_get_io_chunk_type(w));
   mem_len = 0; io_n = 0; io_png = w;
   if (setjmp(png_jmpbuf(w))) { png_destroy_write_struct(&w, &wi); return; }
   png_set_write_fn(w, NULL, io_write, mem_flush);
   png_set_IHDR(w, wi, 4, 1, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
   (void)t; /* a tEXt chunk reaches the callback in pieces upstream and whole here (ABI-002) */
   png_write_info(w, wi);
   png_write_chunk(w, (png_const_bytep)"vpAg", (png_const_bytep)"data", 4);
   png_write_row(w, row);
   png_write_end(w, wi);
   io_print("write");
   printf("after write: %#x %08x\n", png_get_io_state(w), png_get_io_chunk_type(w));
   png_destroy_write_struct(&w, &wi);
   {
      png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop ri = png_create_info_struct(r);
      png_byte out[4]; const png_byte *sg; int k;
      mem_pos = 0; io_n = 0; io_png = r;
      if (setjmp(png_jmpbuf(r))) { png_destroy_read_struct(&r, &ri, NULL); return; }
      printf("signature before: %s\n", png_get_signature(r, ri) ? "set" : "NULL");
      png_set_read_fn(r, NULL, io_read);
      png_read_info(r, ri);
      png_read_row(r, out, NULL);
      png_read_end(r, ri);
      io_print("read");
      sg = png_get_signature(r, ri);
      printf("signature:");
      for (k = 0; k < 8; k++) printf(" %u", sg[k]);
      printf("\nsignature NULLs: %s %s\n", png_get_signature(NULL, ri) ? "set" : "NULL", png_get_signature(r, NULL) ? "set" : "NULL");
      png_destroy_read_struct(&r, &ri, NULL);
   }
   {
      /* The application reads the first three bytes itself. */
      png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop ri = png_create_info_struct(r);
      const png_byte *sg; int k;
      mem_pos = 3; io_n = 0; io_png = r;
      if (setjmp(png_jmpbuf(r))) { png_destroy_read_struct(&r, &ri, NULL); return; }
      png_set_sig_bytes(r, 3);
      png_set_read_fn(r, NULL, io_read);
      png_read_info(r, ri);
      sg = png_get_signature(r, ri);
      printf("signature after 3:");
      for (k = 0; k < 8; k++) printf(" %u", sg[k]);
      printf("\n");
      png_destroy_read_struct(&r, &ri, NULL);
   }
}

/* ------------------------------------------------- review of PR #199 */

/* png_set_IHDR stores the header, then checks it, then sets the channels and
   the row size: after a recovered "Invalid IHDR data" they are as they were. */
static void ihdr_recovered(void)
{
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   SECTION("png_set_IHDR, an invalid header recovered from");
   if (setjmp(png_jmpbuf(p)) == 0) png_set_IHDR(p, i, 0, 0, 8, PNG_COLOR_TYPE_RGB_ALPHA, 0, 0, 0);
   printf("  channels %u rowbytes %lu\n", png_get_channels(p, i), (unsigned long)png_get_rowbytes(p, i));
   png_destroy_write_struct(&p, &i);
}

/* The default flush with a NULL io_ptr calls fflush(NULL), which flushes
   every output stream: a byte waiting in a fully buffered file reaches it. */
static long file_size(FILE *f)
{
   struct stat st;
   return fstat(fileno(f), &st) == 0 ? (long)st.st_size : -1;
}
static void default_flush_without_io(void)
{
   FILE *f = tmpfile();
   png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop i = png_create_info_struct(p);
   png_byte row[2] = { 1, 2 };
   SECTION("the default flush with a NULL io_ptr");
   if (f == NULL) { printf("SKIP default-flush tmpfile() failed\n"); png_destroy_write_struct(&p, &i); return; }
   setvbuf(f, NULL, _IOFBF, 4096);
   fputc('x', f);
   mem_len = 0;
   if (setjmp(png_jmpbuf(p)) == 0)
   {
      long before;
      png_set_write_fn(p, NULL, mem_write, NULL);
      png_set_IHDR(p, i, 1, 2, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
      png_write_info(p, i);
      png_write_row(p, row);
      before = file_size(f);
      png_write_flush(p);
      printf("  bytes in the file before %ld, after %ld\n", before, file_size(f));
   }
   png_destroy_write_struct(&p, &i);
   fclose(f);
}

/* png_get_sCAL_fixed writes the unit, then the width, then the height,
   converting each in turn: an overflow raises with what came before it
   written. */
static int scal_unit;
static png_fixed_point scal_w, scal_h;
static void scal_fixed_order(void)
{
   static const char *pairs[2][2] = { { "100000", "1" }, { "1", "100000" } };
   int k;
   SECTION("png_get_sCAL_fixed, an overflow in a value");
   for (k = 0; k < 2; k++)
   {
      png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop i = png_create_info_struct(p);
      scal_unit = -1; scal_w = -1; scal_h = -1;
      png_set_sCAL_s(p, i, 1, pairs[k][0], pairs[k][1]);
      if (setjmp(png_jmpbuf(p)) == 0) png_get_sCAL_fixed(p, i, &scal_unit, &scal_w, &scal_h);
      printf("  %s by %s: unit %d width %ld height %ld\n", pairs[k][0], pairs[k][1], scal_unit, (long)scal_w, (long)scal_h);
      png_destroy_write_struct(&p, &i);
   }
}

/* png_get_sCAL and png_get_sCAL_fixed read the stored text with C's atof,
   so the application's LC_NUMERIC decides the decimal point. */
static void scal_in_a_comma_locale(void)
{
   static const char *names[] = { "de_DE.UTF-8", "de_DE.utf8", "de_DE", "fr_FR.UTF-8", "fr_FR.utf8", NULL };
   png_structp p;
   png_infop i;
   int k, unit = 0;
   double w = 0, h = 0;
   png_fixed_point fw = 0, fh = 0;
   const char *set = NULL;
   SECTION("png_get_sCAL in a locale with a decimal comma");
   for (k = 0; names[k] != NULL && set == NULL; k++) set = setlocale(LC_NUMERIC, names[k]);
   if (set == NULL || localeconv()->decimal_point[0] != ',')
   {
      printf("SKIP scal-locale no locale with a decimal comma\n");
      setlocale(LC_NUMERIC, "C");
      return;
   }
   p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   i = png_create_info_struct(p);
   if (setjmp(png_jmpbuf(p)) == 0)
   {
      png_set_sCAL_s(p, i, 1, "2.5", "0.5");
      png_get_sCAL(p, i, &unit, &w, &h);
      png_get_sCAL_fixed(p, i, &unit, &fw, &fh);
      setlocale(LC_NUMERIC, "C");
      printf("  width %g height %g, fixed %ld %ld\n", w, h, (long)fw, (long)fh);
   }
   setlocale(LC_NUMERIC, "C");
   png_destroy_write_struct(&p, &i);
}

/* The frees of a destroy see the struct's fields, the last one (the
   struct's own block) included: libpng makes it through a full copy. */
static int io_frees, io_frees_seen, limit_frees_seen;
static void io_reading_free(png_structp p, png_voidp b)
{
   io_frees++;
   if (png_get_io_ptr(p) == (png_voidp)&io_frees) io_frees_seen++;
   if (png_get_user_width_max(p) == 77 && png_get_user_height_max(p) == 88) limit_frees_seen++;
   free(b);
}
static void destroy_copy_fields(void)
{
   png_structp p = png_create_write_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, NULL, refusing_malloc, io_reading_free);
   png_infop i = png_create_info_struct(p);
   SECTION("a destroy's frees see the struct's fields");
   png_set_write_fn(p, &io_frees, mem_write, mem_flush);
   png_set_user_limits(p, 77, 88);
   io_frees = io_frees_seen = limit_frees_seen = 0;
   png_destroy_write_struct(&p, &i);
   printf("  every free saw io_ptr: %s; the user limits: %s\n", io_frees > 0 && io_frees_seen == io_frees ? "yes" : "no", io_frees > 0 && limit_frees_seen == io_frees ? "yes" : "no");
}

/* A version mismatch's warning gets a struct that holds the memory hooks:
   png_get_mem_ptr returns the mem_ptr given. */
static int mismatch_mark;
static void mismatch_warn(png_structp p, png_const_charp m)
{
   printf("  warning: %s; mem_ptr %s\n", m ? m : "(NULL)", png_get_mem_ptr(p) == (png_voidp)&mismatch_mark ? "as given" : "not as given");
}
static void mismatch_mem_ptr(void)
{
   png_structp r;
   SECTION("a version mismatch with memory hooks");
   r = png_create_read_struct_2("2.0.0", NULL, err, mismatch_warn, &mismatch_mark, refusing_malloc, plain_free);
   printf("  created: %s\n", r ? "yes" : "no");
   if (r) png_destroy_read_struct(&r, NULL, NULL);
}

/* png_reset_zstream on a read that has started its zlib stream: zlib's
   inflateReset, nothing else; the next row reads the rest of the stream as
   the start of a new one. */
static void reset_started_zstream(void)
{
   png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop wi = png_create_info_struct(w);
   png_byte row[8] = { 1, 2, 3, 4, 5, 6, 7, 8 };
   int y;
   SECTION("png_reset_zstream on a started stream");
   mem_len = 0;
   if (setjmp(png_jmpbuf(w)) == 0)
   {
      png_set_write_fn(w, NULL, mem_write, mem_flush);
      png_set_IHDR(w, wi, 8, 4, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
      png_write_info(w, wi);
      for (y = 0; y < 4; y++) png_write_row(w, row);
      png_write_end(w, wi);
   }
   png_destroy_write_struct(&w, &wi);
   {
      png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop ri = png_create_info_struct(r);
      png_byte got[8];
      mem_pos = 0;
      if (setjmp(png_jmpbuf(r)) == 0)
      {
         png_set_read_fn(r, NULL, mem_read);
         png_read_info(r, ri);
         png_read_row(r, got, NULL);
         printf("  row 0: %u..%u\n", got[0], got[7]);
         printf("  reset: %d\n", png_reset_zstream(r));
         for (y = 1; y < 4; y++) { png_read_row(r, got, NULL); printf("  row %d: %u..%u\n", y, got[0], got[7]); }
      }
      png_destroy_read_struct(&r, &ri, NULL);
   }
}

/* Interlaced rows wide enough that a pass's combine takes more than 64
   pieces (CB2: the C API hands them over 64 at a time): 1 bit gray 1040
   wide (130 one-byte pieces a row) and 8 bit gray 600 wide (75 pieces in
   pass 0), read into rows and into display rows, hashed after each pass. */
static void wide_combine(void)
{
   static const struct { int depth; png_uint_32 width; } kinds[] = { { 1, 1040 }, { 8, 600 } };
   static png_byte rows[8][1040];
   unsigned k;
   int display;
   SECTION("read rows: wide interlaced combine");
   for (k = 0; k < sizeof kinds / sizeof kinds[0]; k++)
   {
      png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop wi = png_create_info_struct(w);
      size_t rowbytes = (kinds[k].width * (png_uint_32)kinds[k].depth + 7) / 8;
      int passes, pass, y;
      unsigned s = 99;
      img_len = 0;
      if (setjmp(png_jmpbuf(w))) { png_destroy_write_struct(&w, &wi); printf("depth %d: write failed\n", kinds[k].depth); continue; }
      png_set_write_fn(w, NULL, img_write, mem_flush);
      png_set_IHDR(w, wi, kinds[k].width, 8, kinds[k].depth, PNG_COLOR_TYPE_GRAY, PNG_INTERLACE_ADAM7, 0, 0);
      png_write_info(w, wi);
      for (y = 0; y < 8; y++) { size_t x; for (x = 0; x < rowbytes; x++) { s = s * 1103515245u + 12345u; rows[y][x] = (png_byte)(s >> 16); } }
      passes = png_set_interlace_handling(w);
      for (pass = 0; pass < passes; pass++) for (y = 0; y < 8; y++) png_write_row(w, rows[y]);
      png_write_end(w, wi);
      png_destroy_write_struct(&w, &wi);
      if (img_len > sizeof img) { printf("depth %d: image too large\n", kinds[k].depth); continue; }
      for (display = 0; display < 2; display++)
      {
         png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
         png_infop ri = png_create_info_struct(r);
         memset(rows, 0x5a, sizeof rows);
         img_pos = 0;
         printf("depth %d width %u %s:", kinds[k].depth, (unsigned)kinds[k].width, display ? "display rows" : "rows");
         if (setjmp(png_jmpbuf(r)) == 0)
         {
            png_set_read_fn(r, NULL, img_read);
            png_read_info(r, ri);
            passes = png_set_interlace_handling(r);
            png_read_update_info(r, ri);
            for (pass = 0; pass < passes; pass++)
            {
               for (y = 0; y < 8; y++) png_read_row(r, display ? NULL : rows[y], display ? rows[y] : NULL);
               printf(" %016llx", fnv64(&rows[0][0], sizeof rows));
            }
            png_read_end(r, ri);
            printf("\n");
         }
         else
            printf(" failed\n");
         png_destroy_read_struct(&r, &ri, NULL);
      }
   }
}

/* png_read_png refuses an image whose row-pointer table would not fit 32
   bits (CVE-2004-0599): a 1-pixel-wide gray image 0x20000000 rows high, with
   the user limits raised so png_read_info accepts it. Only with 8 byte
   pointers: with 4 the table would fit, and the read would allocate it. */
static void read_png_too_high(void)
{
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   const unsigned char hdr[13] = { 0, 0, 0, 1, 0x20, 0, 0, 0, 8, 0, 0, 0, 0 };
   unsigned char png[64];
   size_t n = 8;
   png_structp p;
   png_infop i;
   SECTION("png_read_png too high");
   if (sizeof(png_bytep) != 8)
   {
      printf("  skipped: pointers of %u bytes\n", (unsigned)sizeof(png_bytep));
      return;
   }
   memcpy(png, sig, 8);
   n += put_chunk(png + n, "IHDR", hdr, 13);
   n += put_chunk(png + n, "IDAT", hdr, 0);
   n += put_chunk(png + n, "IEND", hdr, 0);
   p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   i = png_create_info_struct(p);
   png_set_user_limits(p, 0x7fffffffu, 0x7fffffffu);
   memcpy(mem, png, n); mem_len = n; mem_pos = 0;
   png_set_read_fn(p, NULL, mem_read);
   if (setjmp(png_jmpbuf(p)) == 0)
   {
      /* The refusal comes before any row is allocated or read. */
      png_read_png(p, i, PNG_TRANSFORM_IDENTITY, NULL);
      printf("  read\n");
   }
   png_destroy_read_struct(&p, &i, NULL);
}

/* Every chunk block within png_set_chunk_malloc_max's limit
   (CVE-2017-12652; ML1): a 4 x 2 gray image with a tEXt of 7 bytes
   (png_read_buffer is asked for 8, with the NUL), an unknown vpAg of 100
   bytes kept always (png_cache_unknown_chunk), and an IDAT of 21 bytes read
   in png_read_IDAT_data's steps of at most the limit. Each limit prints
   what was kept and the size of every read png_read_image made. */
static size_t limit_reads[64];
static int limit_nreads, limit_logging;
static void limit_read(png_structp p, png_bytep d, size_t n)
{
   if (limit_logging && limit_nreads < 64) limit_reads[limit_nreads++] = n;
   mem_read(p, d, n);
}

static void chunk_memory_limit(void)
{
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   static const unsigned char hdr[13] = { 0, 0, 0, 4, 0, 0, 0, 2, 8, 0, 0, 0, 0 };
   static const unsigned char raw[10] = { 0, 1, 2, 3, 4, 0, 5, 6, 7, 8 };
   static const size_t limits[6] = { 0, 7, 8, 99, 100, 3 };
   unsigned char z[21], vpag[100], png[256];
   unsigned long a = 1, b = 0;
   size_t n = 8, k;
   SECTION("chunk memory limit");
   /* A stored zlib stream of the two rows. */
   z[0] = 0x78; z[1] = 0x01; z[2] = 0x01; z[3] = 10; z[4] = 0; z[5] = 0xf5; z[6] = 0xff;
   memcpy(z + 7, raw, 10);
   for (k = 0; k < 10; k++) { a = (a + raw[k]) % 65521; b = (b + a) % 65521; }
   z[17] = (unsigned char)(b >> 8); z[18] = (unsigned char)b; z[19] = (unsigned char)(a >> 8); z[20] = (unsigned char)a;
   memset(vpag, 7, sizeof vpag);
   memcpy(png, sig, 8);
   n += put_chunk(png + n, "IHDR", hdr, 13);
   n += put_chunk(png + n, "tEXt", (const unsigned char *)"k\0hello", 7);
   n += put_chunk(png + n, "vpAg", vpag, sizeof vpag);
   n += put_chunk(png + n, "IDAT", z, sizeof z);
   n += put_chunk(png + n, "IEND", hdr, 0);
   for (k = 0; k < sizeof limits / sizeof limits[0]; k++)
   {
      static png_byte rows[2][4];
      png_bytep rp[2] = { rows[0], rows[1] };
      png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      png_infop i = png_create_info_struct(p);
      png_textp t = NULL;
      png_unknown_chunkp u = NULL;
      volatile int finished = 0;
      int r;
      printf("limit %zu\n", limits[k]);
      memcpy(mem, png, n); mem_len = n; mem_pos = 0;
      limit_nreads = 0; limit_logging = 0;
      png_set_read_fn(p, NULL, limit_read);
      png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_ALWAYS, NULL, 0);
      png_set_chunk_malloc_max(p, limits[k]);
      if (setjmp(png_jmpbuf(p)) == 0)
      {
         png_read_info(p, i);
         printf("  texts %d unknown %d\n", png_get_text(p, i, &t, NULL), png_get_unknown_chunks(p, i, &u));
         limit_logging = 1;
         png_read_image(p, rp);
         limit_logging = 0;
         png_read_end(p, NULL);
         finished = 1;
      }
      printf("  reads:");
      for (r = 0; r < limit_nreads; r++) printf(" %zu", limit_reads[r]);
      printf("\n  rows %u %u %u\n", rows[0][0], rows[1][3], (unsigned)finished);
      png_destroy_read_struct(&p, &i, NULL);
      if (!finished) printf("BROKEN-FIXTURE chunk memory limit %zu\n", limits[k]);
   }
}

int main(void)
{
   setvbuf(stdout, NULL, _IONBF, 0);
   ihdr_getters();
   phys_getters();
   offs_getters();
   chunk_getters();
   byte_helpers();
   messages();
   conversions();
   double_setters();
   limits_and_misc();
   write_config();
   read_transforms();
   chrm_maths();
   options();
   window_option();
   io_state_test();
   filler_write();
   invert_alpha_trns_case(1);
   invert_alpha_trns_case(0);
   progressive_tests();
   rgb_to_gray_sources();
   simplified_header();
   simplified_pixels();
   simplified_background_unread();
   simplified_colormap_sizes();
   simplified_finish_read_refusals();
   simplified_writer();
   simplified_refusals();
   simplified_moves();
   signed_chunk_values();
   progressive_unstarted();
   progressive_palette_max();
   progressive_info_saves();
   plte_idat_order();
   iccp_head_refusals();
   iccp_profile_layout();
   chunk_gamma_order();
   ihdr_decode();
   signature_verdicts();
   malloc_warn_sites();
   iccp_reader_refusals();
   decompress_verdicts();
   idat_outcomes();
   idat_past_adam7();
   malloc_family_with_hooks();
   status_callbacks();
   start_read_image();
   rtran_refusals();
   intrapixel_rows();
   combine_alias();
   progressive_null_data();
   ihdr_recovered();
   default_flush_without_io();
   scal_fixed_order();
   scal_in_a_comma_locale();
   destroy_copy_fields();
   mismatch_mem_ptr();
   reset_started_zstream();
   palette_sbit_shift();
   palette_trns_alpha();
   gray_background_choices();
   palette_invert_trns();
   keep_list_merge();
   wide_combine();
   write_user_transform_depth();
   read_png_too_high();
   chunk_memory_limit();
   return 0;
}
