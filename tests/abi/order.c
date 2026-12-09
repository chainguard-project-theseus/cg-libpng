/*
 * tests/abi/order.c — what happens when png_start_read_image or
 * png_read_update_info is called before png_read_info (ABI-006).
 *
 * It writes a 4000 by 4, 8-bit gray PNG into memory, then reads it three
 * ways and prints where the first error came from: in the normal order,
 * with png_start_read_image first, and with png_read_update_info first.
 * The width is what makes libpng 1.6.59 fail: it sizes its row buffers
 * from a width of 0 and stops at the first png_read_row.
 *
 * The output differs between libpng 1.6.59 and cg-libpng on purpose.
 * ci/abi.sh requires each library's output to be the one ABI-006 says.
 */
#include <png.h>
#include <setjmp.h>
#include <stdio.h>
#include <string.h>

#define W 4000
#define H 4

static png_byte stream[1 << 16];
static size_t stream_len, stream_pos;
static const char *stage;
static char message[128];

static void warn(png_structp p, png_const_charp m) { (void)p; (void)m; }

static void err(png_structp p, png_const_charp m)
{
   snprintf(message, sizeof message, "%s", m);
   longjmp(png_jmpbuf(p), 1);
}

static void put(png_structp p, png_bytep d, size_t n)
{
   (void)p;
   if (stream_len + n <= sizeof stream) memcpy(stream + stream_len, d, n);
   stream_len += n;
}

static void flush(png_structp p) { (void)p; }

static void get(png_structp p, png_bytep d, size_t n)
{
   if (stream_pos + n > stream_len) png_error(p, "short read");
   memcpy(d, stream + stream_pos, n);
   stream_pos += n;
}

static int make(void)
{
   static png_byte row[W];
   png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop wi = png_create_info_struct(w);
   int y;
   if (setjmp(png_jmpbuf(w))) { png_destroy_write_struct(&w, &wi); return 0; }
   png_set_write_fn(w, NULL, put, flush);
   png_set_IHDR(w, wi, W, H, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
   png_write_info(w, wi);
   memset(row, 0x55, sizeof row);
   for (y = 0; y < H; y++) png_write_row(w, row);
   png_write_end(w, wi);
   png_destroy_write_struct(&w, &wi);
   return 1;
}

/* order: 0 the normal one, 1 png_start_read_image first, 2
 * png_read_update_info first. */
static void read_it(const char *label, int order)
{
   static png_byte row[W + 64];
   png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop ri = png_create_info_struct(r);
   int y;
   stream_pos = 0;
   if (setjmp(png_jmpbuf(r)))
   {
      printf("%s: error in %s: %s\n", label, stage, message);
      png_destroy_read_struct(&r, &ri, NULL);
      return;
   }
   png_set_read_fn(r, NULL, get);
   stage = "png_start_read_image";
   if (order == 1) png_start_read_image(r);
   stage = "png_read_update_info";
   if (order == 2) png_read_update_info(r, ri);
   stage = "png_read_info";
   png_read_info(r, ri);
   stage = "png_read_row";
   for (y = 0; y < H; y++) png_read_row(r, row, NULL);
   stage = "png_read_end";
   png_read_end(r, ri);
   printf("%s: rows read\n", label);
   png_destroy_read_struct(&r, &ri, NULL);
}

int main(void)
{
   if (!make()) { printf("could not write the test image\n"); return 1; }
   read_it("normal order", 0);
   read_it("png_start_read_image before png_read_info", 1);
   read_it("png_read_update_info before png_read_info", 2);
   return 0;
}
