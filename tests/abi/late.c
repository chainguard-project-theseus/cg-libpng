/*
 * tests/abi/late.c — png_set_filler, png_set_add_alpha and png_set_packing
 * called after png_read_update_info or png_start_read_image (ABI-020).
 *
 * It writes three small PNGs into memory (8-bit RGB, 2-bit gray, 8-bit
 * gray), and for each setter and each way of starting it reads the header,
 * starts, makes the late call and prints whether the call returned or
 * where its error came from. A second pass turns on png_set_benign_errors
 * first and prints each warning the call raises. It stops there: no row is
 * read.
 *
 * The output differs between libpng 1.6.59 and cg-libpng on purpose.
 * ci/abi.sh requires each library's output to be the one ABI-020 says.
 */
#include <png.h>
#include <setjmp.h>
#include <stdio.h>
#include <string.h>

#define W 4
#define H 2

static png_byte stream[3][1024];
static size_t stream_len[3], stream_pos;
static int current;
/* Where the call stands; static, so a longjmp back to the setjmp sees it. */
static const char *stage;
static char message[128];

static void warn(png_structp p, png_const_charp m) { (void)p; printf("warning: %s; ", m); }

static void err(png_structp p, png_const_charp m)
{
   snprintf(message, sizeof message, "%s", m);
   longjmp(png_jmpbuf(p), 1);
}

static void put(png_structp p, png_bytep d, size_t n)
{
   (void)p;
   if (stream_len[current] + n <= sizeof stream[current])
      memcpy(stream[current] + stream_len[current], d, n);
   stream_len[current] += n;
}

static void flush(png_structp p) { (void)p; }

static void get(png_structp p, png_bytep d, size_t n)
{
   if (stream_pos + n > stream_len[current]) png_error(p, "short read");
   memcpy(d, stream[current] + stream_pos, n);
   stream_pos += n;
}

static const int depths[3] = { 8, 2, 8 };
static const int types[3] = { PNG_COLOR_TYPE_RGB, PNG_COLOR_TYPE_GRAY, PNG_COLOR_TYPE_GRAY };
static const char *images[3] = { "8-bit RGB", "2-bit gray", "8-bit gray" };

static int make(int k)
{
   static png_byte row[W * 3];
   png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop wi = png_create_info_struct(w);
   int y;
   current = k;
   if (setjmp(png_jmpbuf(w))) { png_destroy_write_struct(&w, &wi); return 0; }
   png_set_write_fn(w, NULL, put, flush);
   png_set_IHDR(w, wi, W, H, depths[k], types[k], 0, 0, 0);
   png_write_info(w, wi);
   memset(row, 0x55, sizeof row);
   for (y = 0; y < H; y++) png_write_row(w, row);
   png_write_end(w, wi);
   png_destroy_write_struct(&w, &wi);
   return stream_len[k] <= sizeof stream[k];
}

/* setter: 0 png_set_filler, 1 png_set_add_alpha, 2 png_set_packing.
 * start: 0 png_read_update_info, 1 png_start_read_image.
 * benign: png_set_benign_errors(r, 1) before the late call. */
static void late(int setter, int image, int start, int benign)
{
   static const char *setters[3] = { "png_set_filler", "png_set_add_alpha", "png_set_packing" };
   static const char *starts[2] = { "png_read_update_info", "png_start_read_image" };
   png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop ri = png_create_info_struct(r);
   current = image;
   stream_pos = 0;
   stage = "png_read_info";
   printf("%s on %s after %s%s: ", setters[setter], images[image], starts[start],
          benign ? ", benign errors" : "");
   if (setjmp(png_jmpbuf(r)))
   {
      printf("error in %s: %s\n", stage, message);
      png_destroy_read_struct(&r, &ri, NULL);
      return;
   }
   png_set_read_fn(r, NULL, get);
   png_read_info(r, ri);
   stage = starts[start];
   if (start == 0) png_read_update_info(r, ri); else png_start_read_image(r);
   if (benign) png_set_benign_errors(r, 1);
   stage = setters[setter];
   if (setter == 0) png_set_filler(r, 0xff, PNG_FILLER_AFTER);
   else if (setter == 1) png_set_add_alpha(r, 0xff, PNG_FILLER_AFTER);
   else png_set_packing(r);
   printf("returned\n");
   png_destroy_read_struct(&r, &ri, NULL);
}

int main(void)
{
   int k, start, benign;
   for (k = 0; k < 3; k++)
      if (!make(k)) { printf("could not write the %s image\n", images[k]); return 1; }
   for (benign = 0; benign < 2; benign++)
      for (start = 0; start < 2; start++)
      {
         late(0, 0, start, benign);
         late(1, 0, start, benign);
         late(2, 1, start, benign);
         late(2, 2, start, benign);
      }
   return 0;
}
