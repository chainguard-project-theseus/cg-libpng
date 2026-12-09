/*
 * tests/abi/create.c — an error raised while a creator runs.
 *
 * png_create_read_struct_2 is given a malloc_fn that calls png_error on its
 * first call, and no error function, so the default handler runs. libpng
 * 1.6.59 makes the struct under a setjmp (png.c), so the error comes back to
 * the creator, which returns NULL; cg-libpng runs the allocation under the
 * setjmp of csrc/safe_execute.c and does the same. The creator runs in a
 * child so that an abort would show as a status.
 *
 * ci/abi.sh requires both libraries to print "creator returned NULL".
 */
#include <png.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

static png_voidp raising_malloc(png_structp p, png_alloc_size_t n)
{
   (void)n;
   png_error(p, "the allocator gave up");
   return NULL;
}

static void plain_free(png_structp p, png_voidp ptr)
{
   (void)p;
   free(ptr);
}

int main(void)
{
   pid_t child;
   int status = 0;
   fflush(stdout);
   child = fork();
   if (child < 0) return 2;
   if (child == 0)
   {
      png_structp r;
      if (!freopen("/dev/null", "w", stderr)) _exit(3);
      r = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL, NULL, raising_malloc, plain_free);
      _exit(r ? 10 : 0);
   }
   if (waitpid(child, &status, 0) < 0) return 2;
   if (WIFEXITED(status))
      printf("creator %s\n", WEXITSTATUS(status) == 0 ? "returned NULL" : "returned a struct");
   else if (WIFSIGNALED(status))
      printf("creator died of signal %d\n", WTERMSIG(status));
   return 0;
}
