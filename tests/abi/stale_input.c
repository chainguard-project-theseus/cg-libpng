/*
 * tests/abi/stale_input.c — png_read_end called before any row, after a jump
 * out of png_read_info in the middle of an iCCP chunk (ABI-021).
 *
 * The iCCP chunk holds a profile whose header is bad, so png_read_info
 * raises while zlib still holds input from the chunk (benign errors off,
 * the error function jumps). The program overwrites the stack the chunk's
 * handler used with a fill, calls png_read_end, and prints how it ended, for
 * two fills.
 *
 * The output differs between libpng 1.6.59 and cg-libpng on purpose:
 * ci/abi.sh requires cg-libpng's lines to be the ones ABI-021 says, and
 * prints Wolfi's, which inflate what the handler's popped frame still holds.
 */
#include <png.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned char file[1024];
static size_t file_len, file_pos;
static char message[256];
static jmp_buf jump;

static unsigned long crc_of(const unsigned char *b, size_t n)
{
   unsigned long c = 0xffffffffUL;
   size_t i;
   int k;
   for (i = 0; i < n; i++)
   {
      c ^= b[i];
      for (k = 0; k < 8; k++) c = (c & 1) ? 0xedb88320UL ^ (c >> 1) : c >> 1;
   }
   return c ^ 0xffffffffUL;
}

static size_t chunk(unsigned char *out, const char *name, const unsigned char *data, size_t n)
{
   png_save_uint_32(out, (png_uint_32)n);
   memcpy(out + 4, name, 4);
   if (n) memcpy(out + 8, data, n);
   png_save_uint_32(out + 8 + n, (png_uint_32)crc_of(out + 4, 4 + n));
   return 12 + n;
}

/* A zlib stream of two blocks: a stored block of 132 bytes (a profile with
   no signature, its length field 132), then a final block of fixed Huffman
   codes for nine zero bytes. zlib parses the second block's header once the
   first block's bytes are out, so what it still holds is the nine literals,
   the end code and the Adler-32. */
static size_t stream_of_two_blocks(unsigned char *out)
{
   size_t n = 0, k;
   unsigned long a = 1, b = 0, bits = 0;
   int nbits = 0, i;
   out[n++] = 0x78; out[n++] = 0x01;
   out[n++] = 0; out[n++] = 132; out[n++] = 0; out[n++] = (unsigned char)~132; out[n++] = 0xff;
   for (k = 0; k < 132 + 9; k++)
   {
      unsigned char c = k == 3 ? 132 : 0;
      if (k < 132) { out[n++] = c; a = (a + c) % 65521UL; }
      b = (b + a) % 65521UL;
   }
   n = 7 + 132;
#define BITS(v, count) do { bits |= (unsigned long)(v) << nbits; nbits += (count); \
      while (nbits >= 8) { out[n++] = (unsigned char)bits; bits >>= 8; nbits -= 8; } } while (0)
   BITS(1, 1); BITS(1, 2);
   for (k = 0; k < 9; k++) for (i = 7; i >= 0; i--) BITS((0x30 >> i) & 1, 1);
   BITS(0, 7);
   if (nbits > 0) out[n++] = (unsigned char)bits;
   png_save_uint_32(out + n, (png_uint_32)((b << 16) | a));
   return n + 4;
}

static void build(void)
{
   static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
   static const unsigned char gray[13] = { 0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0 };
   static const unsigned char idat[10] = { 0x78, 0x9c, 0x63, 0x60, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01 };
   unsigned char data[300];
   size_t n;
   memcpy(data, "k\0\0", 3);
   n = 3 + stream_of_two_blocks(data + 3);
   memcpy(file, sig, 8);
   file_len = 8;
   file_len += chunk(file + file_len, "IHDR", gray, 13);
   file_len += chunk(file + file_len, "iCCP", data, n);
   file_len += chunk(file + file_len, "IDAT", idat, sizeof idat);
   file_len += chunk(file + file_len, "IEND", NULL, 0);
   file_pos = 0;
}

static void read_fn(png_structp p, png_bytep d, size_t n)
{
   if (file_pos + n > file_len) png_error(p, "short read");
   memcpy(d, file + file_pos, n);
   file_pos += n;
}

static void err(png_structp p, png_const_charp m)
{
   (void)p;
   snprintf(message, sizeof message, "%s", m);
   longjmp(jump, 7);
}

static void warn(png_structp p, png_const_charp m) { (void)p; (void)m; }

__attribute__((noinline)) static void scribble(int fill)
{
   volatile unsigned char pad[16384];
   size_t k;
   for (k = 0; k < sizeof pad; k++) pad[k] = (unsigned char)fill;
}

static void run(int fill)
{
   png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   png_infop ri = png_create_info_struct(r);
   volatile int rc;
   char info_error[256];
   build();
   png_set_read_fn(r, NULL, read_fn);
   png_set_benign_errors(r, 0);
   message[0] = 0;
   if ((rc = setjmp(jump)) == 0) png_read_info(r, ri);
   snprintf(info_error, sizeof info_error, "%s", message);
   scribble(fill);
   message[0] = 0;
   if (rc != 0 && (rc = setjmp(jump)) == 0) png_read_end(r, ri);
   printf("fill %02x: png_read_info error \"%s\", png_read_end %s \"%s\"\n", fill, info_error,
      rc ? "raised" : "returned", message);
   png_destroy_read_struct(&r, &ri, NULL);
}

int main(void)
{
   run(0x00);
   run(0xff);
   return 0;
}
