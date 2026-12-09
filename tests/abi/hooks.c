/*
 * tests/abi/hooks.c — memory hooks (design 5.5).
 *
 * Creates read and write structs with png_create_read_struct_2 and
 * png_create_write_struct_2, with no hooks and with hooks, and calls
 * png_set_mem_fn with no functions and with functions. It prints what came
 * back, which warning or error the application saw, and whether the
 * application's malloc_fn was called. Then it writes a small image with a
 * text chunk and reads it back through hooks that count the blocks they
 * hand out, and prints whether every block came back. Last, it reads an image
 * and destroys the struct with a free_fn that raises (png_error) on its nth
 * call, as upstream's own tests do, and prints whether the error reached the
 * application's handler; and destroys a struct whose large jump buffer's
 * free raises, which the destroy ignores.
 *
 * ci/abi.sh requires cg-libpng and libpng 1.6.59 to print the same.
 */
#include <png.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char message[160];
static int malloc_calls;
static long live_blocks;
static long bad_frees;

static void warn(png_structp p, png_const_charp m)
{
   (void)p;
   snprintf(message, sizeof message, "%s", m);
}

static void err(png_structp p, png_const_charp m)
{
   snprintf(message, sizeof message, "%s", m);
   longjmp(png_jmpbuf(p), 1);
}

static png_voidp counting_malloc(png_structp p, png_alloc_size_t n)
{
   void *block;
   (void)p;
   malloc_calls++;
   block = malloc(n);
   if (block) live_blocks++;
   return block;
}

/* bad_frees counts frees of NULL; that a block is freed once and with the
   pointer it was given is checked by the pool in the unit tests
   (mem_family.rs). */
static void counting_free(png_structp p, png_voidp ptr)
{
   (void)p;
   if (ptr == NULL) { bad_frees++; return; }
   live_blocks--;
   free(ptr);
}

static int marker_a, marker_b;

/* A creator with these hooks: what came back and what the application saw. */
static void creator(const char *label, int write, png_malloc_ptr m, png_free_ptr f)
{
   png_structp p;
   message[0] = 0;
   malloc_calls = 0;
   if (write)
      p = png_create_write_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, &marker_a, m, f);
   else
      p = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, &marker_a, m, f);
   printf("%s: %s, %s%s, hook malloc called: %s\n", label, p ? "struct" : "NULL",
      message[0] ? "warning: " : "no warning", message, malloc_calls ? "yes" : "no");
   if (!p) return;
   if (write) png_destroy_write_struct(&p, NULL);
   else png_destroy_read_struct(&p, NULL, NULL);
}

static unsigned char stream[8192];
static size_t stream_len, stream_pos;

static void stream_write(png_structp p, png_bytep d, size_t n)
{
   (void)p;
   if (stream_len + n <= sizeof stream) memcpy(stream + stream_len, d, n);
   stream_len += n;
}

static void stream_flush(png_structp p) { (void)p; }

static void stream_read(png_structp p, png_bytep d, size_t n)
{
   if (stream_pos + n > stream_len) png_error(p, "end of stream");
   memcpy(d, stream + stream_pos, n);
   stream_pos += n;
}

/* Write an 8 by 8 gray image with a text chunk, an eXIf chunk and a
   compressed text chunk; read it back; report the rows, the chunks and the
   blocks the hooks still hold. */
static void round_trip(void)
{
   png_structp w, r;
   png_infop wi, ri;
   png_byte rows[8][8];
   png_bytep row_ptrs[8];
   png_text t[2];
   png_byte exif[10] = { 'M', 'M', 0, 42, 0, 0, 0, 8, 0, 0 };
   png_textp got_text;
   int n_text = 0, y, x, same = 1;
   png_uint_32 exif_len = 0;
   png_bytep got_exif = NULL;

   live_blocks = 0; bad_frees = 0; malloc_calls = 0; stream_len = 0; stream_pos = 0;
   for (y = 0; y < 8; y++) for (x = 0; x < 8; x++) rows[y][x] = (png_byte)(y * 31 + x * 7);

   w = png_create_write_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, &marker_a, counting_malloc, counting_free);
   wi = png_create_info_struct(w);
   if (setjmp(png_jmpbuf(w)))
   {
      printf("round trip: write error: %s\n", message);
      png_destroy_write_struct(&w, &wi);
      return;
   }
   png_set_write_fn(w, NULL, stream_write, stream_flush);
   png_set_IHDR(w, wi, 8, 8, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
   memset(t, 0, sizeof t);
   t[0].compression = PNG_TEXT_COMPRESSION_NONE; t[0].key = (png_charp)"Title"; t[0].text = (png_charp)"plain"; t[0].text_length = 5;
   t[1].compression = PNG_TEXT_COMPRESSION_zTXt; t[1].key = (png_charp)"Note"; t[1].text = (png_charp)"squeezed squeezed squeezed"; t[1].text_length = 26;
   png_set_text(w, wi, t, 2);
   png_set_eXIf_1(w, wi, 10, exif);
   png_write_info(w, wi);
   for (y = 0; y < 8; y++) png_write_row(w, rows[y]);
   png_write_end(w, wi);
   png_destroy_write_struct(&w, &wi);
   printf("round trip: wrote %zu bytes, hooks used: %s, live blocks after the write: %ld\n",
      stream_len, malloc_calls ? "yes" : "no", live_blocks);
   /* The read's own count: a reader that took its blocks elsewhere says no. */
   malloc_calls = 0;

   r = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, &marker_b, counting_malloc, counting_free);
   ri = png_create_info_struct(r);
   if (setjmp(png_jmpbuf(r)))
   {
      printf("round trip: read error: %s\n", message);
      png_destroy_read_struct(&r, &ri, NULL);
      return;
   }
   png_set_read_fn(r, NULL, stream_read);
   png_read_info(r, ri);
   for (y = 0; y < 8; y++) row_ptrs[y] = rows[y];
   memset(rows, 0, sizeof rows);
   png_read_image(r, row_ptrs);
   png_read_end(r, ri);
   for (y = 0; y < 8; y++) for (x = 0; x < 8; x++) if (rows[y][x] != (png_byte)(y * 31 + x * 7)) same = 0;
   png_get_text(r, ri, &got_text, &n_text);
   png_get_eXIf_1(r, ri, &exif_len, &got_exif);
   printf("round trip: rows %s, %d text chunks, first '%s'='%s', second '%s'='%s', eXIf %u bytes\n",
      same ? "match" : "differ", n_text,
      n_text > 0 ? got_text[0].key : "", n_text > 0 ? got_text[0].text : "",
      n_text > 1 ? got_text[1].key : "", n_text > 1 ? got_text[1].text : "", (unsigned)exif_len);
   png_destroy_read_struct(&r, &ri, NULL);
   printf("round trip: hooks used: %s, live blocks after the read: %ld, bad frees: %ld\n",
      malloc_calls ? "yes" : "no", live_blocks, bad_frees);
}

static int free_calls, raise_at;

/* A free_fn that gives up on its raise_at'th call: the block it was given is
   not freed, and png_error does not return. */
static const char *free_label;
static void raising_free(png_structp p, png_voidp ptr)
{
   if (++free_calls == raise_at)
   {
      raise_at = 0;
      png_error(p, "free hook gives up");
   }
   live_blocks--;
   free(ptr);
}

/* Read the image `round_trip` wrote, through hooks whose free_fn raises on
   its nth call during the destroy. png_destroy_read_struct destroys the info
   first, so the first frees are the rows the info owns (8 here) and its
   table; the zlib stream and the png_struct come after them. */
static void destroy_raising(int n)
{
   png_structp r;
   png_infop ri;
   message[0] = 0;
   stream_pos = 0;
   r = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, &marker_b, counting_malloc, raising_free);
   ri = png_create_info_struct(r);
   if (setjmp(png_jmpbuf(r)))
   {
      printf("destroy with free call %s raising: the read failed: %s\n", free_label, message);
      return;
   }
   png_set_read_fn(r, NULL, stream_read);
   png_read_png(r, ri, 0, NULL);
   free_calls = 0;
   raise_at = n;
   message[0] = 0;
   if (setjmp(png_jmpbuf(r)))
      printf("destroy with free call %s raising: the error reached the application's handler: %s\n", free_label, message);
   else
   {
      png_destroy_read_struct(&r, &ri, NULL);
      printf("destroy with free call %s raising: no error reached the application\n", free_label);
   }
}

/* The same for a writer: its compressor is live at the destroy. */
static void destroy_raising_write(int n)
{
   png_structp w;
   png_infop wi;
   png_byte row[8];
   int y;
   message[0] = 0;
   stream_len = 0;
   memset(row, 7, sizeof row);
   w = png_create_write_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, &marker_b, counting_malloc, raising_free);
   wi = png_create_info_struct(w);
   if (setjmp(png_jmpbuf(w)))
   {
      printf("destroy of a writer with free call %s raising: the write failed: %s\n", free_label, message);
      return;
   }
   png_set_write_fn(w, NULL, stream_write, stream_flush);
   png_set_IHDR(w, wi, 8, 8, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
   png_write_info(w, wi);
   for (y = 0; y < 8; y++) png_write_row(w, row);
   png_write_end(w, wi);
   free_calls = 0;
   raise_at = n;
   message[0] = 0;
   if (setjmp(png_jmpbuf(w)))
      printf("destroy of a writer with free call %s raising: the error reached the application's handler: %s\n", free_label, message);
   else
   {
      png_destroy_write_struct(&w, &wi);
      printf("destroy of a writer with free call %s raising: no error reached the application\n", free_label);
   }
}

/* A write callback that writes a compressed chunk of its own while the
   library is writing one: on its `reenter_at`th call after the outer zTXt's
   header, it calls png_write_info with a second info holding a zTXt. The
   outer chunk's pieces must survive that. */
static png_infop reenter_info;
static int reenter_at, reenter_calls, reenter_fired;
static size_t reenter_total;
static void reenter_write(png_structp p, png_bytep d, size_t n)
{
   (void)d;
   reenter_total += n;
   if (reenter_at > 0 && ++reenter_calls == reenter_at && !reenter_fired)
   {
      reenter_fired = 1;
      png_write_info(p, reenter_info);
   }
}

static void reenter_compressed(int at)
{
   static char big[8000], small[200];
   png_structp w;
   png_infop wi;
   png_text t, t2;
   int k;
   srand(1);
   for (k = 0; k < 7999; k++) big[k] = (char)(33 + rand() % 90);
   for (k = 0; k < 199; k++) small[k] = (char)(33 + rand() % 90);
   live_blocks = 0; bad_frees = 0; message[0] = 0;
   reenter_at = 0; reenter_calls = 0; reenter_fired = 0; reenter_total = 0;
   w = png_create_write_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, &marker_a, counting_malloc, counting_free);
   wi = png_create_info_struct(w);
   reenter_info = png_create_info_struct(w);
   if (setjmp(png_jmpbuf(w)))
   {
      printf("re-entrant compressed chunk at call %d: error: %s\n", at, message);
      png_destroy_info_struct(w, &reenter_info);
      png_destroy_write_struct(&w, &wi);
      return;
   }
   png_set_write_fn(w, NULL, reenter_write, stream_flush);
   png_set_compression_buffer_size(w, 64);
   png_set_IHDR(w, wi, 4, 4, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
   memset(&t, 0, sizeof t);
   t.compression = PNG_TEXT_COMPRESSION_zTXt; t.key = (png_charp)"Big"; t.text = big;
   png_set_text(w, wi, &t, 1);
   memset(&t2, 0, sizeof t2);
   t2.compression = PNG_TEXT_COMPRESSION_zTXt; t2.key = (png_charp)"Small"; t2.text = small;
   png_set_text(w, reenter_info, &t2, 1);
   png_write_sig(w);
   /* Calls 1 to 3 are IHDR's header, data and CRC, and 4 is the zTXt's
      header, its keyword and compression byte: the compressed data starts
      at call 6. */
   reenter_at = at;
   png_write_info(w, wi);
   png_destroy_info_struct(w, &reenter_info);
   png_destroy_write_struct(&w, &wi);
   printf("re-entrant compressed chunk at call %d: %s, %zu bytes, live blocks after the destroy: %ld, bad frees: %ld\n",
      at, reenter_fired ? "re-entered" : "not re-entered", reenter_total, live_blocks, bad_frees);
}

/* A free_fn that raises when it is given the application's large jump buffer,
   which a destroy frees after the struct (png_free_jmpbuf). No error
   function: the default handler jumps to the jmp_buf the library sets for
   that free, and the error is ignored. */
static png_voidp big_jmpbuf;
static int big_raised;
static void raising_free_for_jmpbuf(png_structp p, png_voidp ptr)
{
   if (ptr != NULL && ptr == big_jmpbuf)
   {
      big_raised = 1;
      big_jmpbuf = NULL;
      png_error(p, "free hook gives up");
   }
   free(ptr);
}

static void destroy_big_jmpbuf(void)
{
   png_structp r = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL, &marker_b, counting_malloc, raising_free_for_jmpbuf);
   big_jmpbuf = png_set_longjmp_fn(r, longjmp, sizeof (jmp_buf) + 64);
   big_raised = 0;
   png_destroy_read_struct(&r, NULL, NULL);
   printf("destroy with the large jump buffer's free raising: the destroy returned, the error %s\n",
      big_raised ? "was raised" : "was not raised");
}

int main(void)
{
   png_structp r = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, NULL, err, warn, &marker_a, NULL, NULL);
   if (!r) { printf("could not create a read struct\n"); return 1; }
   printf("NULL hooks: struct, mem_ptr %s\n", png_get_mem_ptr(r) == &marker_a ? "kept" : "lost");
   png_set_mem_fn(r, &marker_b, NULL, NULL);
   printf("png_set_mem_fn with NULL functions: mem_ptr %s\n", png_get_mem_ptr(r) == &marker_b ? "kept" : "lost");
   message[0] = 0;
   if (setjmp(png_jmpbuf(r)))
      printf("png_set_mem_fn with functions: error: %s\n", message);
   else
   {
      png_set_mem_fn(r, &marker_a, counting_malloc, counting_free);
      printf("png_set_mem_fn with functions: accepted\n");
   }
   png_destroy_read_struct(&r, NULL, NULL);

   creator("read creator with hooks", 0, counting_malloc, counting_free);
   creator("write creator with hooks", 1, counting_malloc, counting_free);
   creator("write creator with only free_fn", 1, NULL, counting_free);
   round_trip();
   {
      static const int ordinals[] = { 1, 2, 3, 5 };
      static const char *names[] = { "1", "2", "3", "5" };
      unsigned k;
      int total;
      for (k = 0; k < 4; k++) { free_label = names[k]; destroy_raising(ordinals[k]); }
      for (k = 0; k < 4; k++) { free_label = names[k]; destroy_raising_write(ordinals[k]); }
      /* The frees at the end of a destroy (the buffers, the zlib stream, the
         jump buffer) are counted from the last, since the two libraries do
         not free the same number of blocks. The last free is the struct
         itself: an error raised there jumps into freed memory, in libpng
         too, so it is not tried. */
      free_label = "past the last"; destroy_raising(1000000); total = free_calls;
      for (k = 0; k < 3; k++)
      {
         static const char *last[] = { "second to last", "third to last", "fourth to last" };
         free_label = last[k]; destroy_raising(total - 1 - (int)k);
      }
      free_label = "past the last"; destroy_raising_write(1000000); total = free_calls;
      for (k = 0; k < 3; k++)
      {
         static const char *last[] = { "second to last", "third to last", "fourth to last" };
         free_label = last[k]; destroy_raising_write(total - 1 - (int)k);
      }
   }
   destroy_big_jmpbuf();
   reenter_compressed(6);
   reenter_compressed(7);
   reenter_compressed(9);
   return 0;
}
