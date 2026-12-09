/* tests/abi/throw.cpp: a C++ exception thrown from each of the application's
 * callbacks and from the default warning's write to stderr, and a thread
 * cancelled inside a stream and inside fread. With
 * Wolfi's libpng each unwinds through libpng's C frames to the application's
 * catch. With cg-libpng an exception ends in std::terminate at
 * csrc/call_out.c, and a cancellation cancels the thread without running
 * the destructors of its frames (ABI-018). ci/abi.sh builds this against
 * both and checks each case.
 *
 * Each case runs in its own process, so a library that aborts shows as
 * "killed by signal 6" instead of ending the run.
 */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE /* fopencookie */
#endif
#include <png.h>
#include <atomic>
#include <pthread.h>
#include <sched.h>

#include <csetjmp>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <sys/wait.h>
#include <unistd.h>
#include <vector>

namespace {

std::vector<unsigned char> image;   /* a 4x4 gray PNG with one unknown chunk */
size_t image_pos;
std::vector<unsigned char> written;
int which;                          /* the callback that throws */
void *big_block;                    /* the first block of 5000 bytes or more: zlib's */

enum {
   ERROR_FN, WARNING_FN, READ_FN, PROGRESSIVE_INFO, PROGRESSIVE_ROW, PROGRESSIVE_END,
   MALLOC_FN, MALLOC_FN_IN_ZLIB, FREE_FN, FREE_FN_IN_ZLIB, WRITE_FN, FLUSH_FN,
   READ_STATUS_FN, WRITE_STATUS_FN, READ_TRANSFORM_FN, WRITE_TRANSFORM_FN,
   USER_CHUNK_FN, LONGJMP_FN, STDIO_READ, IMAGE_BEGIN_READ, IMAGE_FINISH_READ,
   IMAGE_WRITE, IMAGE_CANCEL, FILE_CANCEL, DEFAULT_WARNING, CASES
};

const char *const names[CASES] = {
   "error_fn", "warning_fn", "read_fn", "progressive info", "progressive row",
   "progressive end", "malloc_fn", "malloc_fn inside zlib", "free_fn",
   "free_fn inside zlib", "write_fn", "flush_fn", "read row status",
   "write row status", "read user transform", "write user transform",
   "user chunk", "longjmp_fn", "stdio read (fopencookie, default I/O)",
   "png_image_begin_read_from_stdio (fopencookie)",
   "png_image_finish_read (fopencookie)",
   "png_image_write_to_stdio (fopencookie)",
   "png_image_finish_read, thread cancelled in the stream",
   "png_read_info on a pipe (png_init_io), thread cancelled in fread",
   "default warning's write to stderr (fopencookie)",
};

void raise(int when, const char *what)
{
   if (which == when) throw std::runtime_error(what);
}

void on_error(png_structp, png_const_charp m) { raise(ERROR_FN, m); }
void on_warning(png_structp, png_const_charp m) { raise(WARNING_FN, m); }

void read_data(png_structp p, png_bytep d, size_t n)
{
   raise(READ_FN, "read_fn");
   if (image_pos + n > image.size()) png_error(p, "short read");
   memcpy(d, image.data() + image_pos, n);
   image_pos += n;
}

void write_data(png_structp, png_bytep d, size_t n)
{
   raise(WRITE_FN, "write_fn");
   written.insert(written.end(), d, d + n);
}

void flush_data(png_structp) { raise(FLUSH_FN, "flush_fn"); }

void info_cb(png_structp p, png_infop i)
{
   raise(PROGRESSIVE_INFO, "info");
   png_read_update_info(p, i);
}

void row_cb(png_structp, png_bytep, png_uint_32, int) { raise(PROGRESSIVE_ROW, "row"); }
void end_cb(png_structp, png_infop) { raise(PROGRESSIVE_END, "end"); }

png_voidp hook_malloc(png_structp, png_alloc_size_t n)
{
   void *b;
   raise(MALLOC_FN, "malloc_fn");
   if (which == MALLOC_FN_IN_ZLIB && n >= 5000) throw std::runtime_error("malloc_fn inside zlib");
   b = malloc(n);
   if (n >= 5000 && big_block == NULL) big_block = b;
   return b;
}

void hook_free(png_structp, png_voidp b)
{
   /* The block is freed before the throw, so the run leaks nothing. */
   free(b);
   if (b != NULL && b == big_block) raise(FREE_FN_IN_ZLIB, "free_fn inside zlib");
   else if (b != NULL) raise(FREE_FN, "free_fn");
}

void read_status(png_structp, png_uint_32, int) { raise(READ_STATUS_FN, "read row status"); }
void write_status(png_structp, png_uint_32, int) { raise(WRITE_STATUS_FN, "write row status"); }
void read_transform(png_structp, png_row_infop, png_bytep) { raise(READ_TRANSFORM_FN, "read user transform"); }
void write_transform(png_structp, png_row_infop, png_bytep) { raise(WRITE_TRANSFORM_FN, "write user transform"); }
int user_chunk(png_structp, png_unknown_chunkp) { raise(USER_CHUNK_FN, "user chunk"); return 1; }

[[noreturn]] void throwing_longjmp(jmp_buf, int) { throw std::runtime_error("longjmp_fn"); }

ssize_t cookie_read(void *, char *, size_t) { throw std::runtime_error("stdio read"); }

/* A stream over the test image that throws, or is cancelled, once a read
   reaches `throw_at`. */
size_t stream_pos, throw_at;
bool cancel_instead;
ssize_t image_read(void *, char *buf, size_t n)
{
   if (stream_pos + n > throw_at)
   {
      if (cancel_instead) { pthread_testcancel(); return 0; }
      throw std::runtime_error("image stream read");
   }
   size_t left = image.size() - stream_pos, k = n < left ? n : left;
   memcpy(buf, image.data() + stream_pos, k);
   stream_pos += k;
   return (ssize_t)k;
}
ssize_t image_write(void *, const char *, size_t) { throw std::runtime_error("image stream write"); }

/* stderr as a stream whose write throws. The write puts the real stderr back
   first, so std::terminate's message (ours) still reaches the output. */
FILE *real_stderr;
ssize_t stderr_write(void *, const char *, size_t)
{
   stderr = real_stderr;
   throw std::runtime_error("stderr write");
}

/* png_warning on a struct with no warning function: the default warning
   writes to stderr (csrc/call_out.c, pngrs_console, with ours). */
void default_warning()
{
   png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
   cookie_io_functions_t io = { NULL, stderr_write, NULL, NULL };
   FILE *fp = fopencookie(NULL, "w", io);
   setvbuf(fp, NULL, _IONBF, 0);
   real_stderr = stderr;
   stderr = fp;
   png_warning(p, "default warning");
   stderr = real_stderr;
   png_destroy_read_struct(&p, NULL, NULL);
}

size_t first_idat()
{
   for (size_t k = 12; k + 4 <= image.size(); k++)
      if (memcmp(image.data() + k, "IDAT", 4) == 0) return k - 4;
   return image.size();
}

void simplified_read(size_t at)
{
   png_image im;
   std::vector<unsigned char> px(64);
   cookie_io_functions_t io = { image_read, NULL, NULL, NULL };
   stream_pos = 0; throw_at = at;
   FILE *fp = fopencookie(NULL, "r", io);
   memset(&im, 0, sizeof im);
   im.version = PNG_IMAGE_VERSION;
   if (!png_image_begin_read_from_stdio(&im, fp)) { printf("  begin failed: %s\n", im.message); return; }
   im.format = PNG_FORMAT_GRAY;
   png_image_finish_read(&im, NULL, px.data(), 0, NULL);
   printf("  finished: %s\n", im.message);
}

/* Set once the main thread has called pthread_cancel: the thread waits for
   it, spinning (no cancellation point), so the cancel is pending when the
   stream's read tests for it, however the two threads are scheduled. */
std::atomic<bool> cancel_sent(false);

/* Says whether the cancellation ran the destructors of the thread's own
   frames, above the library's. */
struct Mark
{
   ~Mark() { printf("  a destructor in the cancelled thread's frame ran\n"); }
};

void *cancel_thread(void *)
{
   int old;
   Mark mark;
   pthread_setcanceltype(PTHREAD_CANCEL_DEFERRED, &old);
   while (!cancel_sent.load()) sched_yield();
   cancel_instead = true;
   simplified_read(first_idat() + 8);
   return NULL;
}

/* The default I/O on a plain FILE: fread reaches read(2), a cancellation
   point, with the cancel pending. */
FILE *pipe_in;
void *file_cancel_thread(void *)
{
   int old;
   Mark mark;
   pthread_setcanceltype(PTHREAD_CANCEL_DEFERRED, &old);
   while (!cancel_sent.load()) sched_yield();
   png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
   png_infop i = png_create_info_struct(p);
   if (setjmp(png_jmpbuf(p)) == 0)
   {
      png_init_io(p, pipe_in);
      png_read_info(p, i);
   }
   png_destroy_read_struct(&p, &i, NULL);
   return NULL;
}

void make_image()
{
   png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
   png_infop wi = png_create_info_struct(w);
   png_unknown_chunk unk;
   png_byte row[4] = { 1, 2, 3, 4 };
   int y;
   if (setjmp(png_jmpbuf(w))) { fprintf(stderr, "could not write the test image\n"); exit(2); }
   which = -1;
   written.clear();
   png_set_write_fn(w, NULL, write_data, flush_data);
   png_set_IHDR(w, wi, 4, 4, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
   memset(&unk, 0, sizeof unk);
   memcpy(unk.name, "prIv", 5);
   unk.data = row; unk.size = 4; unk.location = PNG_HAVE_IHDR;
   png_set_keep_unknown_chunks(w, PNG_HANDLE_CHUNK_ALWAYS, NULL, 0);
   png_set_unknown_chunks(w, wi, &unk, 1);
   png_write_info(w, wi);
   for (y = 0; y < 4; y++) png_write_row(w, row);
   png_write_end(w, wi);
   png_destroy_write_struct(&w, &wi);
   image = written;
}

void read_case()
{
   if (which == DEFAULT_WARNING) { default_warning(); return; }
   png_structp p = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, NULL,
      which == LONGJMP_FN ? NULL : on_error, on_warning, NULL, hook_malloc, hook_free);
   png_infop i = png_create_info_struct(p);
   std::vector<unsigned char> data = image;
   png_byte row[4];
   int y;
   if (which == ERROR_FN || which == LONGJMP_FN) data[29] ^= 0xff;   /* the IHDR CRC */
   if (which == LONGJMP_FN) png_set_longjmp_fn(p, throwing_longjmp, sizeof (jmp_buf));
   png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_ALWAYS, NULL, 0);
   png_set_read_user_chunk_fn(p, NULL, user_chunk);
   if (which == WARNING_FN) png_warning(p, "warning_fn");
   if (which == IMAGE_BEGIN_READ) { simplified_read(0); return; }
   if (which == IMAGE_FINISH_READ) { simplified_read(first_idat() + 8); return; }
   if (which == IMAGE_CANCEL)
   {
      pthread_t t;
      void *res;
      /* The thread cancels itself at its next cancellation point, inside
         the stream's read during png_image_finish_read. */
      cancel_sent = false;
      pthread_create(&t, NULL, cancel_thread, NULL);
      pthread_cancel(t);
      cancel_sent = true;
      pthread_join(t, &res);
      printf("  thread %s\n", res == PTHREAD_CANCELED ? "cancelled" : "returned");
      throw std::runtime_error("thread joined");
   }
   if (which == FILE_CANCEL)
   {
      pthread_t t;
      void *res;
      int fds[2];
      if (pipe(fds) != 0 || write(fds[1], image.data(), image.size()) != (ssize_t)image.size())
         throw std::runtime_error("no pipe");
      pipe_in = fdopen(fds[0], "rb");
      cancel_sent = false;
      pthread_create(&t, NULL, file_cancel_thread, NULL);
      pthread_cancel(t);
      cancel_sent = true;
      pthread_join(t, &res);
      printf("  thread %s\n", res == PTHREAD_CANCELED ? "cancelled" : "returned");
      throw std::runtime_error("thread joined");
   }
   if (which == IMAGE_WRITE)
   {
      png_image im;
      unsigned char px[16] = {0};
      cookie_io_functions_t io = { NULL, image_write, NULL, NULL };
      FILE *fp = fopencookie(NULL, "w", io);
      setvbuf(fp, NULL, _IONBF, 0);
      memset(&im, 0, sizeof im);
      im.version = PNG_IMAGE_VERSION; im.width = 4; im.height = 4; im.format = PNG_FORMAT_GRAY;
      png_image_write_to_stdio(&im, fp, 0, px, 0, NULL);
      printf("  written: %s\n", im.message);
      return;
   }
   if (which == STDIO_READ)
   {
      cookie_io_functions_t io = { cookie_read, NULL, NULL, NULL };
      FILE *fp = fopencookie(NULL, "r", io);
      png_init_io(p, fp);
      try { png_read_info(p, i); } catch (...) { png_destroy_read_struct(&p, &i, NULL); throw; }
   }
   else if (which >= PROGRESSIVE_INFO && which <= PROGRESSIVE_END)
   {
      png_set_progressive_read_fn(p, NULL, info_cb, row_cb, end_cb);
      png_process_data(p, i, data.data(), data.size());
   }
   else
   {
      image = data; image_pos = 0;
      png_set_read_fn(p, NULL, read_data);
      png_set_read_status_fn(p, read_status);
      png_set_read_user_transform_fn(p, read_transform);
      png_read_info(p, i);
      png_read_update_info(p, i);
      for (y = 0; y < 4; y++) png_read_row(p, row, NULL);
      png_read_end(p, i);
   }
   png_destroy_read_struct(&p, &i, NULL);
}

void write_case()
{
   png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, on_error, on_warning);
   png_infop wi = png_create_info_struct(w);
   png_byte row[4] = { 5, 6, 7, 8 };
   int y;
   written.clear();
   png_set_write_fn(w, NULL, write_data, flush_data);
   png_set_write_status_fn(w, write_status);
   png_set_write_user_transform_fn(w, write_transform);
   png_set_IHDR(w, wi, 4, 4, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
   png_write_info(w, wi);
   /* png_write_flush does nothing once every row is written. */
   for (y = 0; y < 4; y++)
   {
      png_write_row(w, row);
      if (y == 1) png_write_flush(w);
   }
   png_write_end(w, wi);
   png_destroy_write_struct(&w, &wi);
}

void run()
{
   bool writes = which == WRITE_FN || which == FLUSH_FN || which == WRITE_STATUS_FN || which == WRITE_TRANSFORM_FN;
   try
   {
      if (writes) write_case(); else read_case();
      printf("  returned without the exception\n");
   }
   catch (const std::exception &e)
   {
      printf("  caught \"%s\"\n", e.what());
   }
}

} /* namespace */

int main()
{
   setvbuf(stdout, NULL, _IONBF, 0);
   make_image();
   for (int k = 0; k < CASES; k++)
   {
      int status;
      pid_t child;
      printf("%s:\n", names[k]);
      child = fork();
      if (child == 0)
      {
         which = k; big_block = NULL;
         run();
         _exit(0);
      }
      waitpid(child, &status, 0);
      if (!WIFEXITED(status)) printf("  killed by signal %d\n", WTERMSIG(status));
   }
   return 0;
}
