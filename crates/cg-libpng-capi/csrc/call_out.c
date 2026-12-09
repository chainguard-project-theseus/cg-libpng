/*
 * crates/cg-libpng-capi/csrc/call_out.c: every call into application code,
 * and every C library call that is a cancellation point, made from C (design
 * 5.2, ABI-018).
 *
 * build.rs compiles this file without unwind tables and without sibling
 * calls (-fno-exceptions -fno-asynchronous-unwind-tables -fno-unwind-tables
 * -fno-optimize-sibling-calls), so each function below has a frame of its
 * own that the unwinder cannot pass. An unwind that starts in application
 * code therefore never reaches a Rust frame, which the Rust reference leaves
 * undefined for a C++ exception at an extern "C" boundary, and RFC 2945 for a
 * forced unwind across any frame:
 *
 * - a C++ exception finds no handler past this frame, and the C++ runtime
 *   calls std::terminate, which aborts;
 * - a thread cancellation (glibc's forced unwind) stops here and glibc
 *   longjmps to the thread's start, over this frame and the library's Rust
 *   frames above it, which hold nothing to drop while application code runs,
 *   as for a longjmp out of an error function (design 4.3).
 *
 * A longjmp out of a callback passes these frames as any C frame.
 */
#include <stdio.h>

#include <png.h>

/* Each callback is called through the type png.h gives it, which is the type
 * the application defines it with: a call through another type is undefined
 * (C11 6.5.2.2p9). The fence passes the structs as void *. The read and
 * write row status functions share pngrs_call_row_status, and the
 * progressive info and end functions pngrs_call_info: png.h gives each pair
 * the same type. */

void pngrs_call_msg(png_error_ptr f, void *png, const char *message)
{
   f((png_structp)png, message);
}

void *pngrs_call_malloc(png_malloc_ptr f, void *png, png_alloc_size_t size)
{
   return f((png_structp)png, size);
}

void pngrs_call_free(png_free_ptr f, void *png, void *block)
{
   f((png_structp)png, block);
}

void pngrs_call_longjmp(png_longjmp_ptr f, void *buf, int val)
{
   f(*(jmp_buf *)buf, val);
}

int pngrs_call_user_chunk(png_user_chunk_ptr f, void *png, void *chunk)
{
   return f((png_structp)png, (png_unknown_chunkp)chunk);
}

void pngrs_call_row_status(png_read_status_ptr f, void *png, png_uint_32 row, int pass)
{
   f((png_structp)png, row, pass);
}

void pngrs_call_user_transform(png_user_transform_ptr f, void *png, void *row_info, png_bytep row)
{
   f((png_structp)png, (png_row_infop)row_info, row);
}

void pngrs_call_info(png_progressive_info_ptr f, void *png, void *info)
{
   f((png_structp)png, (png_infop)info);
}

void pngrs_call_row(png_progressive_row_ptr f, void *png, png_bytep row, png_uint_32 number, int pass)
{
   f((png_structp)png, row, number, pass);
}

void pngrs_call_rw(png_rw_ptr f, void *png, png_bytep data, size_t length)
{
   f((png_structp)png, data, length);
}

void pngrs_call_flush(png_flush_ptr f, void *png)
{
   f((png_structp)png);
}

/* The C library calls that may run application code (a stream from
   fopencookie) or are cancellation points. */
size_t pngrs_fread(void *ptr, size_t size, size_t n, FILE *stream)
{
   return fread(ptr, size, n, stream);
}

size_t pngrs_fwrite(const void *ptr, size_t size, size_t n, FILE *stream)
{
   return fwrite(ptr, size, n, stream);
}

int pngrs_fflush(FILE *stream)
{
   return fflush(stream);
}

FILE *pngrs_fopen(const char *name, const char *mode)
{
   return fopen(name, mode);
}

int pngrs_fclose(FILE *stream)
{
   return fclose(stream);
}

int pngrs_remove(const char *name)
{
   return remove(name);
}

/* A default warning or error on stderr: the prefix, the text, a newline. */
void pngrs_console(const char *prefix, const char *text, size_t length)
{
   fputs(prefix, stderr);
   fwrite(text, 1, length, stderr);
   fputc('\n', stderr);
}
