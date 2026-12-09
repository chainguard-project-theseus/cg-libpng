/*
 * tests/abi/smoke.c — C ABI smoke test for cg-libpng.
 *
 * Compiled and run by ci/abi.sh against target/release/libpng16.so.16:
 *   cc -o smoke tests/abi/smoke.c -I include/ -L target/release -l:libpng16.so.16
 *
 * The checks hold for upstream's library too: the same program run against
 * Wolfi's libpng must pass (see ci/abi.sh), which checks the test itself.
 * ci/abi.sh compiles that run with -DSMOKE_REFERENCE. The checks that compare outcomes under two fills of a popped stack frame (lt_frame_check) are then printed, not asserted: whether they hold in upstream depends on what its frame layout leaves in the bytes zlib is still pointed at (ABI-021).
 *
 * Add a CHECK to run_checks() for each C API behaviour as it is
 * implemented. While run_checks() holds no checks the program exits 77, which
 * ci/abi.sh prints as SKIP; it never passes without checking.
 */

#include <errno.h>
#include <malloc.h>
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#include "png.h"

static int tests_run = 0;
static int tests_passed = 0;

#define CHECK(name, cond) do { \
    tests_run++; \
    if (cond) { \
        printf("PASS: %s\n", name); \
        tests_passed++; \
    } else { \
        printf("FAIL: %s\n", name); \
    } \
} while (0)

/* What the handlers saw. */
static char last_error[256];
static char last_warning[256];
static void *error_ptr_seen;
static jmp_buf app_jmp;

static char first_warning[256];
static int warning_count;

static void record_warning(png_structp png_ptr, png_const_charp msg)
{
    (void)png_ptr;
    if (warning_count++ == 0)
        snprintf(first_warning, sizeof first_warning, "%s", msg);
    snprintf(last_warning, sizeof last_warning, "%s", msg);
}

static void reset_warnings(void)
{
    warning_count = 0;
    first_warning[0] = 0;
    last_warning[0] = 0;
}

static void noop_write(png_structp png_ptr, png_bytep data, size_t length)
{
    (void)png_ptr; (void)data; (void)length;
}

static void noop_read(png_structp png_ptr, png_bytep data, size_t length)
{
    (void)png_ptr; (void)data; (void)length;
}

/* An error handler that records the message and jumps to the test's own
 * jmp_buf, as applications' handlers do. */
static int jump_armed;

static void jumping_error(png_structp png_ptr, png_const_charp msg)
{
    error_ptr_seen = png_get_error_ptr(png_ptr);
    snprintf(last_error, sizeof last_error, "%s", msg);
    /* Jumping to a setjmp whose frame has returned would loop or crash:
     * outside an armed check, an error ends the test. */
    if (!jump_armed) {
        printf("FAIL: unexpected error outside a check: %s\n", msg);
        fflush(stdout);
        _exit(2);
    }
    jump_armed = 0;
    longjmp(app_jmp, 7);
}

static int user_token;

static void check_version(void)
{
    CHECK("version number", png_access_version_number() == PNG_LIBPNG_VER);
    CHECK("header_ver", strcmp(png_get_header_ver(NULL), PNG_LIBPNG_VER_STRING) == 0);
    /* The bytes upstream returns: the header string ends in a newline and the
     * function appends another. */
    CHECK("header_version", strcmp(png_get_header_version(NULL), PNG_HEADER_VERSION_STRING "\n") == 0);
    CHECK("copyright", strcmp(png_get_copyright(NULL),
        "\nlibpng version " PNG_LIBPNG_VER_STRING "\n"
        "Copyright (c) 2018-2026 Cosmin Truta\n"
        "Copyright (c) 1998-2002,2004,2006-2018 Glenn Randers-Pehrson\n"
        "Copyright (c) 1996-1997 Andreas Dilger\n"
        "Copyright (c) 1995-1996 Guy Eric Schalnat, Group 42, Inc.\n") == 0);
}

static void check_lifecycle(void)
{
    png_structp rp = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
    png_infop ri = rp ? png_create_info_struct(rp) : NULL;
    png_infop re = rp ? png_create_info_struct(rp) : NULL;
    png_structp wp = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
    png_infop wi = wp ? png_create_info_struct(wp) : NULL;

    CHECK("create read struct and infos", rp && ri && re);
    CHECK("create write struct and info", wp && wi);

    png_destroy_read_struct(&rp, &ri, &re);
    CHECK("destroy read clears the pointers", rp == NULL && ri == NULL && re == NULL);
    png_destroy_write_struct(&wp, &wi);
    CHECK("destroy write clears the pointers", wp == NULL && wi == NULL);

    /* Refusals: none of these may crash. */
    CHECK("create info of NULL", png_create_info_struct(NULL) == NULL);
    png_destroy_read_struct(NULL, NULL, NULL);
    png_destroy_write_struct(NULL, NULL);
    rp = NULL;
    png_destroy_read_struct(&rp, NULL, NULL);
    png_destroy_info_struct(NULL, NULL);
    CHECK("destroy of NULL is a no-op", 1);

    /* The info destroyed alone is cleared. */
    rp = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
    ri = png_create_info_struct(rp);
    png_destroy_info_struct(rp, &ri);
    CHECK("destroy info clears the pointer", ri == NULL);
    png_destroy_read_struct(&rp, NULL, NULL);
}

static void check_version_mismatch(void)
{
    png_structp p;

    last_warning[0] = 0;
    p = png_create_read_struct("0.0.1", NULL, NULL, record_warning);
    CHECK("mismatched version creates nothing", p == NULL);
    CHECK("mismatched version warns", strcmp(last_warning,
        "Application built with libpng-0.0.1 but running with " PNG_LIBPNG_VER_STRING) == 0);

    /* The check stops at the second '.', so the patch level may differ. */
    p = png_create_read_struct("1.6.0", NULL, NULL, NULL);
    CHECK("patch level may differ", p != NULL);
    png_destroy_read_struct(&p, NULL, NULL);

    p = png_create_write_struct(NULL, NULL, NULL, NULL);
    CHECK("NULL version creates nothing", p == NULL);
}

static void check_errors(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, &user_token, NULL, NULL);
    int rc;

    CHECK("error ptr round trip", png_get_error_ptr(p) == &user_token);
    CHECK("error ptr of NULL", png_get_error_ptr(NULL) == NULL);

    /* The default handler jumps to the application's jmp_buf with 1. */
    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_error(p, "default handler test");
    CHECK("png_error jumps with 1", rc == 1);

    /* A replacement handler runs first, with the error pointer. */
    png_set_error_fn(p, &user_token, jumping_error, record_warning);
    error_ptr_seen = NULL;
    jump_armed = 1;
    rc = setjmp(app_jmp);
    if (rc == 0)
        png_error(p, "replacement handler test");
    jump_armed = 0;
    CHECK("replacement error handler runs", rc == 7 &&
        strcmp(last_error, "replacement handler test") == 0);
    CHECK("handler sees the error ptr", error_ptr_seen == &user_token);

    /* The struct is still destroyable after a jump. */
    png_destroy_read_struct(&p, NULL, NULL);
    CHECK("destroy after an error", p == NULL);
}

static void check_jmpbuf_size(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    void *first = png_set_longjmp_fn(p, longjmp, 1);
    void *again;

    CHECK("jmp_buf for a small size", first != NULL);
    last_warning[0] = 0;
    again = png_set_longjmp_fn(p, longjmp, sizeof(jmp_buf));
    /* A size of 1 fitted the library's own buffer, which is the size of
     * jmp_buf, so asking for that size is not a change. */
    CHECK("jmp_buf size of the library's own", again == first && last_warning[0] == 0);
    last_warning[0] = 0;
    again = png_set_longjmp_fn(p, longjmp, sizeof(jmp_buf) + 1);
    CHECK("changed jmp_buf size warns and returns NULL", again == NULL &&
        strcmp(last_warning, "Application jmp_buf size changed") == 0);
    CHECK("jmp_buf of NULL", png_set_longjmp_fn(NULL, longjmp, sizeof(jmp_buf)) == NULL);
    png_destroy_read_struct(&p, NULL, NULL);

    /* A buffer larger than the library's own is allocated. */
    p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
    CHECK("large jmp_buf", png_set_longjmp_fn(p, longjmp, sizeof(jmp_buf) + 64) != NULL);
    png_destroy_read_struct(&p, NULL, NULL);
}

static void check_benign(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);

    png_set_benign_errors(p, 1);
    png_set_benign_errors(p, 0);
    CHECK("set_benign_errors accepts both values", 1);
    png_destroy_read_struct(&p, NULL, NULL);
}


/* Run png_set_IHDR in a setjmp frame; the return is 0, or the jump value. */
static int set_ihdr(png_structp p, png_infop i, png_uint_32 w, png_uint_32 h,
    int depth, int color, int interlace, int compression, int filter)
{
    int rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_set_IHDR(p, i, w, h, depth, color, interlace, compression, filter);
    return rc;
}

static void check_ihdr(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_infop i = png_create_info_struct(p);
    png_uint_32 w = 0, h = 0;
    int depth = 0, color = 0, interlace = 0, compression = 9, filter = 9;
    int rc;

    reset_warnings();
    CHECK("set_IHDR accepts a valid header",
        set_ihdr(p, i, 17, 9, 8, PNG_COLOR_TYPE_RGB, PNG_INTERLACE_ADAM7, 0, 0) == 0);
    CHECK("valid header warns nothing", warning_count == 0);
    CHECK("get_IHDR returns 1", png_get_IHDR(p, i, &w, &h, &depth, &color,
        &interlace, &compression, &filter) == 1);
    CHECK("get_IHDR values", w == 17 && h == 9 && depth == 8 &&
        color == PNG_COLOR_TYPE_RGB && interlace == PNG_INTERLACE_ADAM7 &&
        compression == 0 && filter == 0);
    CHECK("get_IHDR with NULL outputs", png_get_IHDR(p, i, NULL, NULL, NULL,
        NULL, NULL, NULL, NULL) == 1);
    CHECK("image width, height, interlace", png_get_image_width(p, i) == 17 &&
        png_get_image_height(p, i) == 9 &&
        png_get_interlace_type(p, i) == PNG_INTERLACE_ADAM7);
    CHECK("rowbytes of 8-bit RGB", png_get_rowbytes(p, i) == 51);

    set_ihdr(p, i, 9, 1, 1, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
    CHECK("rowbytes of 1-bit gray, 9 wide", png_get_rowbytes(p, i) == 2);
    set_ihdr(p, i, 3, 1, 4, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
    CHECK("rowbytes of 4-bit gray, 3 wide", png_get_rowbytes(p, i) == 2);
    set_ihdr(p, i, 10, 1, 16, PNG_COLOR_TYPE_RGB_ALPHA, 0, 0, 0);
    CHECK("rowbytes of 16-bit RGBA, 10 wide", png_get_rowbytes(p, i) == 80);

    /* An invalid header warns for each problem, in order, then errors. */
    reset_warnings();
    rc = set_ihdr(p, i, 0, 0, 3, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
    CHECK("invalid header jumps", rc == 1);
    CHECK("invalid header warns in order", warning_count == 3 &&
        strcmp(first_warning, "Image width is zero in IHDR") == 0 &&
        strcmp(last_warning, "Invalid bit depth in IHDR") == 0);
    reset_warnings();
    rc = set_ihdr(p, i, 5, 5, 8, PNG_COLOR_TYPE_PALETTE, 0, 0, 0);
    CHECK("palette at 8 bits is valid", rc == 0 && warning_count == 0);
    rc = set_ihdr(p, i, 5, 5, 16, PNG_COLOR_TYPE_PALETTE, 0, 0, 0);
    CHECK("palette at 16 bits warns of the combination", rc == 1 &&
        strcmp(last_warning, "Invalid color type/bit depth combination in IHDR") == 0);
    reset_warnings();
    rc = set_ihdr(p, i, 5, 5, 8, PNG_COLOR_TYPE_RGB, 0, 0, 1);
    CHECK("unknown filter method", rc == 1 &&
        strcmp(last_warning, "Unknown filter method in IHDR") == 0);
    rc = set_ihdr(p, i, 5, 5, 8, PNG_COLOR_TYPE_RGB, 2, 0, 0);
    CHECK("unknown interlace method", rc == 1 &&
        strcmp(last_warning, "Unknown interlace method in IHDR") == 0);
    rc = set_ihdr(p, i, 5, 5, 8, PNG_COLOR_TYPE_RGB, 0, 1, 0);
    CHECK("unknown compression method", rc == 1 &&
        strcmp(last_warning, "Unknown compression method in IHDR") == 0);
    CHECK("set_IHDR with NULL arguments is a no-op",
        (png_set_IHDR(NULL, i, 1, 1, 8, 0, 0, 0, 0), png_set_IHDR(p, NULL, 1, 1, 8, 0, 0, 0, 0), 1));

    /* The getter checks the header too, so a fresh info raises the error. */
    png_destroy_read_struct(&p, &i, NULL);
    p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    i = png_create_info_struct(p);
    reset_warnings();
    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_get_IHDR(p, i, &w, &h, &depth, &color, &interlace, &compression, &filter);
    CHECK("get_IHDR on an empty info raises the error", rc == 1 &&
        strcmp(first_warning, "Image width is zero in IHDR") == 0);
    CHECK("IHDR getters of NULL", png_get_IHDR(NULL, i, &w, &h, &depth, &color,
        &interlace, &compression, &filter) == 0 && png_get_image_width(NULL, i) == 0 &&
        png_get_image_height(p, NULL) == 0 && png_get_rowbytes(NULL, NULL) == 0 &&
        png_get_interlace_type(NULL, NULL) == 0);
    png_destroy_read_struct(&p, &i, NULL);
}

static void check_limits(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_infop i = png_create_info_struct(p);
    int rc;

    CHECK("default limits", png_get_user_width_max(p) == 1000000 &&
        png_get_user_height_max(p) == 1000000);
    CHECK("default chunk limits", png_get_chunk_cache_max(p) == 1000 &&
        png_get_chunk_malloc_max(p) == 8000000);
    CHECK("limit getters of NULL", png_get_user_width_max(NULL) == 0 &&
        png_get_user_height_max(NULL) == 0 && png_get_chunk_cache_max(NULL) == 0 &&
        png_get_chunk_malloc_max(NULL) == 0);

    png_set_chunk_cache_max(p, 5);
    png_set_chunk_malloc_max(p, 4096);
    png_set_chunk_cache_max(NULL, 1);
    png_set_chunk_malloc_max(NULL, 1);
    CHECK("set chunk limits", png_get_chunk_cache_max(p) == 5 &&
        png_get_chunk_malloc_max(p) == 4096);
    png_set_chunk_cache_max(p, 0);
    png_set_chunk_malloc_max(p, 0);
    CHECK("0 chunk limits: the cache keeps 0, the memory limit is lifted",
        png_get_chunk_cache_max(p) == 0 &&
        png_get_chunk_malloc_max(p) == (png_alloc_size_t)-1);
    png_set_chunk_cache_max(p, 1000);
    png_set_chunk_malloc_max(p, 8000000);

    png_set_user_limits(p, 2000, 3000);
    png_set_user_limits(NULL, 1, 1);
    CHECK("set_user_limits", png_get_user_width_max(p) == 2000 &&
        png_get_user_height_max(p) == 3000);
    rc = set_ihdr(p, i, 2000, 3000, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
    CHECK("a header at the limits is valid", rc == 0);
    reset_warnings();
    rc = set_ihdr(p, i, 2001, 3000, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
    CHECK("width over the limit", rc == 1 &&
        strcmp(last_warning, "Image width exceeds user limit in IHDR") == 0);
    reset_warnings();
    rc = set_ihdr(p, i, 2000, 3001, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
    CHECK("height over the limit", rc == 1 &&
        strcmp(last_warning, "Image height exceeds user limit in IHDR") == 0);
    png_set_user_limits(p, 0x7fffffffU, 0x7fffffffU);
    rc = set_ihdr(p, i, 0x7fffffffU, 1, 8, PNG_COLOR_TYPE_GRAY, 0, 0, 0);
    reset_warnings();
    CHECK("the 31-bit maximum with the limit raised", rc == 0);
    png_destroy_read_struct(&p, &i, NULL);
}

static void check_valid(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
    png_infop i = png_create_info_struct(p);

    CHECK("nothing is valid in a fresh info", png_get_valid(p, i, PNG_INFO_PLTE) == 0 &&
        png_get_valid(p, i, PNG_INFO_tRNS) == 0 && png_get_valid(p, i, 0xffffffffU) == 0);
    CHECK("valid of NULL", png_get_valid(NULL, i, PNG_INFO_PLTE) == 0 &&
        png_get_valid(p, NULL, PNG_INFO_PLTE) == 0);
    png_destroy_read_struct(&p, &i, NULL);
}

static void check_crc_action(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);

    reset_warnings();
    png_set_crc_action(p, PNG_CRC_QUIET_USE, PNG_CRC_QUIET_USE);
    png_set_crc_action(p, PNG_CRC_NO_CHANGE, PNG_CRC_NO_CHANGE);
    png_set_crc_action(p, PNG_CRC_ERROR_QUIT, PNG_CRC_WARN_DISCARD);
    png_set_crc_action(p, PNG_CRC_DEFAULT, PNG_CRC_DEFAULT);
    CHECK("crc actions raise no warning", warning_count == 0);
    png_set_crc_action(p, PNG_CRC_WARN_DISCARD, PNG_CRC_NO_CHANGE);
    CHECK("discarding critical data warns", warning_count == 1 &&
        strcmp(last_warning, "Can't discard critical data on CRC error") == 0);
    png_set_crc_action(NULL, PNG_CRC_QUIET_USE, PNG_CRC_QUIET_USE);
    png_destroy_read_struct(&p, NULL, NULL);
}

static void check_io(void)
{
    static int token;
    png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);

    CHECK("io_ptr of a new struct is NULL", png_get_io_ptr(r) == NULL && png_get_io_ptr(NULL) == NULL);
    reset_warnings();
    png_set_read_fn(r, &token, noop_read);
    CHECK("set_read_fn sets the io_ptr", png_get_io_ptr(r) == &token);
    png_set_read_fn(r, NULL, NULL);
    CHECK("set_read_fn with NULL clears the io_ptr", png_get_io_ptr(r) == NULL);
    png_init_io(r, (png_FILE_p)&token);
    CHECK("init_io sets the io_ptr", png_get_io_ptr(r) == &token);
    CHECK("a reader alone warns nothing", warning_count == 0);

    /* A struct reads or writes: the creators installed the default of their
     * own kind, so the other kind warns, even on a struct nothing else was
     * set on. */
    png_destroy_read_struct(&r, NULL, NULL);
    r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    reset_warnings();
    png_set_write_fn(r, &token, noop_write, NULL);
    CHECK("write_fn on a read struct warns", warning_count == 1 &&
        strcmp(last_warning, "Can't set both read_data_fn and write_data_fn in the same structure") == 0);
    reset_warnings();
    png_set_read_fn(w, &token, noop_read);
    CHECK("read_fn on a write struct warns", warning_count == 1);
    png_destroy_write_struct(&w, NULL);
    w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    reset_warnings();
    png_set_write_fn(w, &token, noop_write, NULL);
    CHECK("write_fn on a write struct sets the io_ptr", warning_count == 0 &&
        png_get_io_ptr(w) == &token);
    png_set_read_fn(NULL, NULL, NULL);
    png_set_write_fn(NULL, NULL, NULL, NULL);
    png_init_io(NULL, NULL);
    CHECK("io setters of NULL are no-ops", 1);
    png_destroy_read_struct(&r, NULL, NULL);
    png_destroy_write_struct(&w, NULL);
}


static void check_simple_chunks(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_infop i = png_create_info_struct(p);
    png_color_16 bg = { 2, 1000, 2000, 3000, 4000 }, *bgp = NULL;
    png_color_8 sb = { 5, 6, 7, 8, 9 }, *sbp = NULL;
    png_uint_32 rx = 0, ry = 0;
    int unit = 99;
    png_int_32 ox = 0, oy = 0;
    png_time t = { 2026, 11, 4, 23, 59, 60 }, bad = { 2026, 13, 4, 0, 0, 0 }, *tp = NULL;

    set_ihdr(p, i, 4, 4, 8, PNG_COLOR_TYPE_PALETTE, 0, 0, 0);

    CHECK("getters return 0 on a fresh info", png_get_bKGD(p, i, &bgp) == 0 &&
        png_get_sBIT(p, i, &sbp) == 0 && png_get_pHYs(p, i, &rx, &ry, &unit) == 0 &&
        png_get_oFFs(p, i, &ox, &oy, &unit) == 0 && png_get_tIME(p, i, &tp) == 0);

    png_set_bKGD(p, i, &bg);
    CHECK("bKGD round trip", png_get_bKGD(p, i, &bgp) == PNG_INFO_bKGD && bgp != NULL &&
        bgp->index == 2 && bgp->red == 1000 && bgp->green == 2000 &&
        bgp->blue == 3000 && bgp->gray == 4000);
    CHECK("bKGD getter with a NULL output", png_get_bKGD(p, i, NULL) == 0);
    png_set_bKGD(p, i, NULL);
    CHECK("bKGD setter with NULL data keeps the value", png_get_bKGD(p, i, &bgp) != 0);

    png_set_sBIT(p, i, &sb);
    CHECK("sBIT round trip", png_get_sBIT(p, i, &sbp) == PNG_INFO_sBIT && sbp != NULL &&
        sbp->red == 5 && sbp->green == 6 && sbp->blue == 7 && sbp->gray == 8 && sbp->alpha == 9);

    png_set_pHYs(p, i, 2835, 5670, PNG_RESOLUTION_METER);
    CHECK("pHYs round trip", png_get_pHYs(p, i, &rx, &ry, &unit) == PNG_INFO_pHYs &&
        rx == 2835 && ry == 5670 && unit == PNG_RESOLUTION_METER);
    CHECK("pHYs with one output", png_get_pHYs(p, i, &rx, NULL, NULL) == PNG_INFO_pHYs);
    CHECK("pHYs with no output", png_get_pHYs(p, i, NULL, NULL, NULL) == 0);

    png_set_oFFs(p, i, -5, 7, PNG_OFFSET_PIXEL);
    CHECK("oFFs round trip", png_get_oFFs(p, i, &ox, &oy, &unit) == PNG_INFO_oFFs &&
        ox == -5 && oy == 7 && unit == PNG_OFFSET_PIXEL);
    CHECK("oFFs needs all outputs", png_get_oFFs(p, i, &ox, &oy, NULL) == 0);

    reset_warnings();
    png_set_tIME(p, i, &t);
    CHECK("tIME round trip", png_get_tIME(p, i, &tp) == PNG_INFO_tIME && tp != NULL &&
        tp->year == 2026 && tp->month == 11 && tp->day == 4 && tp->hour == 23 &&
        tp->minute == 59 && tp->second == 60 && warning_count == 0);
    png_set_tIME(p, i, &bad);
    CHECK("an invalid tIME warns and is ignored", warning_count == 1 &&
        strcmp(last_warning, "Ignoring invalid time value") == 0 &&
        png_get_tIME(p, i, &tp) != 0 && tp->month == 11);

    CHECK("setters of NULL are no-ops", (png_set_bKGD(NULL, i, &bg), png_set_sBIT(p, NULL, &sb),
        png_set_pHYs(NULL, i, 1, 1, 1), png_set_oFFs(p, NULL, 1, 1, 1),
        png_set_tIME(NULL, i, &t), 1));
    png_destroy_read_struct(&p, &i, NULL);
}

static void check_palette_chunks(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_infop i = png_create_info_struct(p);
    png_color pal[3] = { { 1, 2, 3 }, { 4, 5, 6 }, { 7, 8, 9 } }, *got = NULL;
    png_uint_16 hist[3] = { 10, 20, 30 }, *gh = NULL;
    png_byte alpha[2] = { 0, 128 }, *ga = NULL;
    png_color_16 key = { 0, 255, 0, 0, 0 }, *gk = NULL;
    int n = -1, nt = -1, rc;

    set_ihdr(p, i, 4, 4, 8, PNG_COLOR_TYPE_PALETTE, 0, 0, 0);

    CHECK("PLTE is not valid before it is set", png_get_PLTE(p, i, &got, &n) == 0);
    png_set_PLTE(p, i, pal, 3);
    CHECK("PLTE round trip", png_get_PLTE(p, i, &got, &n) == PNG_INFO_PLTE && n == 3 &&
        got != NULL && got[0].red == 1 && got[1].green == 5 && got[2].blue == 9);
    CHECK("PLTE is zero-filled past the count", got[3].red == 0 && got[255].blue == 0);
    CHECK("PLTE is valid", png_get_valid(p, i, PNG_INFO_PLTE) == PNG_INFO_PLTE);

    /* The getter's pointer handed back to the setter must survive. */
    png_set_PLTE(p, i, got, n);
    CHECK("PLTE getter to setter aliasing", png_get_PLTE(p, i, &got, &n) == PNG_INFO_PLTE &&
        n == 3 && got[0].red == 1 && got[2].blue == 9);

    reset_warnings();
    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_set_PLTE(p, i, pal, 257);
    CHECK("too long a palette in an indexed image is an error", rc == 1 && warning_count == 0);
    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_set_PLTE(p, i, NULL, 0);
    CHECK("an empty palette is an error", rc == 1);
    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_set_PLTE(p, i, NULL, 2);
    CHECK("a count without an array is an error", rc == 1);

    CHECK("hIST is not valid before it is set", png_get_hIST(p, i, &gh) == 0);
    png_set_hIST(p, i, hist);
    CHECK("hIST round trip", png_get_hIST(p, i, &gh) == PNG_INFO_hIST && gh != NULL &&
        gh[0] == 10 && gh[1] == 20 && gh[2] == 30);
    png_set_hIST(p, i, NULL);
    CHECK("hIST with NULL data keeps the value", png_get_hIST(p, i, &gh) != 0);

    png_set_tRNS(p, i, alpha, 2, NULL);
    CHECK("tRNS alpha round trip", png_get_tRNS(p, i, &ga, &nt, &gk) == PNG_INFO_tRNS &&
        nt == 2 && ga != NULL && ga[0] == 0 && ga[1] == 128);
    CHECK("tRNS alpha is padded with opaque", ga[2] == 255 && ga[255] == 255);
    /* The decoder reports tRNS only when it holds entries of its own. */
    CHECK("tRNS is not reported valid by a struct with no decoder entries",
        png_get_valid(p, i, PNG_INFO_tRNS) == 0);

    png_free_data(p, i, PNG_FREE_TRNS, 0);
    CHECK("free_data of tRNS", png_get_tRNS(p, i, &ga, &nt, &gk) == 0);
    png_free_data(p, i, PNG_FREE_PLTE, 0);
    CHECK("free_data of PLTE", png_get_PLTE(p, i, &got, &n) == 0 &&
        png_get_valid(p, i, PNG_INFO_PLTE) == 0);
    png_free_data(p, i, PNG_FREE_ALL, -1);
    png_free_data(NULL, i, PNG_FREE_ALL, -1);
    png_free_data(p, NULL, PNG_FREE_ALL, -1);
    CHECK("free_data of everything, and of NULL", png_get_hIST(p, i, &gh) == 0);

    /* Without a palette there is no room for a histogram. */
    reset_warnings();
    png_set_hIST(p, i, hist);
    CHECK("hIST without a palette warns", warning_count == 1 &&
        strcmp(last_warning, "Invalid palette size, hIST allocation skipped") == 0 &&
        png_get_hIST(p, i, &gh) == 0);
    png_destroy_read_struct(&p, &i, NULL);

    /* A grayscale or RGB image takes a colour key, and counts it as one entry. */
    p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    i = png_create_info_struct(p);
    set_ihdr(p, i, 4, 4, 8, PNG_COLOR_TYPE_RGB, 0, 0, 0);
    reset_warnings();
    png_set_tRNS(p, i, NULL, 0, &key);
    CHECK("tRNS colour key round trip", png_get_tRNS(p, i, &ga, &nt, &gk) == PNG_INFO_tRNS &&
        nt == 1 && ga == NULL && gk != NULL && gk->red == 255 && warning_count == 0);
    key.red = 256;
    png_set_tRNS(p, i, NULL, 0, &key);
    CHECK("an out-of-range colour key warns", warning_count == 1 &&
        strcmp(last_warning, "tRNS chunk has out-of-range samples for bit_depth") == 0);
    CHECK("the out-of-range key is stored anyway", png_get_tRNS(p, i, &ga, &nt, &gk) != 0 &&
        gk->red == 256);

    reset_warnings();
    png_set_PLTE(p, i, pal, 300);
    CHECK("too long a palette in an RGB image only warns", warning_count == 1 &&
        strcmp(last_warning, "Invalid palette length") == 0 &&
        png_get_PLTE(p, i, &got, &n) == 0);
    png_set_PLTE(p, i, pal, 3);
    CHECK("a palette in an RGB image is accepted", png_get_PLTE(p, i, &got, &n) == PNG_INFO_PLTE);
    png_destroy_read_struct(&p, &i, NULL);
}


static void check_colour_chunks(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_infop i = png_create_info_struct(p);
    png_fixed_point g = 0, wx, wy, rx, ry, gx, gy, bx, by;
    png_uint_32 max_dl, min_dl, cll, fall;
    double gd = 0;
    int intent = -1, rc;

    CHECK("colour getters return 0 on a fresh info", png_get_gAMA_fixed(p, i, &g) == 0 &&
        png_get_gAMA(p, i, &gd) == 0 && png_get_sRGB(p, i, &intent) == 0 &&
        png_get_cHRM_fixed(p, i, &wx, &wy, &rx, &ry, &gx, &gy, &bx, &by) == 0 &&
        png_get_cLLI_fixed(p, i, &cll, &fall) == 0);

    png_set_gAMA_fixed(p, i, 45455);
    CHECK("gAMA fixed round trip", png_get_gAMA_fixed(p, i, &g) == PNG_INFO_gAMA && g == 45455);
    CHECK("gAMA as a double", png_get_gAMA(p, i, &gd) == PNG_INFO_gAMA &&
        gd > 0.45454 && gd < 0.45456);
    CHECK("gAMA getter with a NULL output", png_get_gAMA_fixed(p, i, NULL) == PNG_INFO_gAMA);
    png_set_gAMA(p, i, 0.5);
    CHECK("gAMA from a double rounds to fixed point", png_get_gAMA_fixed(p, i, &g) != 0 && g == 50000);
    png_set_gAMA(p, i, 0.000004);
    CHECK("gAMA rounds half up at the scale's edge", png_get_gAMA_fixed(p, i, &g) != 0 && g == 0);
    jump_armed = 1;
    rc = setjmp(app_jmp);
    if (rc == 0)
        png_set_gAMA(p, i, 30000.0);
    jump_armed = 0;
    CHECK("gAMA overflow is an error", rc == 7 &&
        strcmp(last_error, "fixed point overflow in png_set_gAMA") == 0);

    png_set_cHRM_fixed(p, i, 31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000);
    CHECK("cHRM round trip", png_get_cHRM_fixed(p, i, &wx, &wy, &rx, &ry, &gx, &gy, &bx, &by) ==
        PNG_INFO_cHRM && wx == 31270 && wy == 32900 && rx == 64000 && ry == 33000 &&
        gx == 30000 && gy == 60000 && bx == 15000 && by == 6000);
    CHECK("cHRM with NULL outputs", png_get_cHRM_fixed(p, i, NULL, NULL, &rx, NULL, NULL, NULL,
        NULL, NULL) == PNG_INFO_cHRM && rx == 64000);

    png_set_sRGB(p, i, PNG_sRGB_INTENT_PERCEPTUAL + 2);
    CHECK("sRGB round trip", png_get_sRGB(p, i, &intent) == PNG_INFO_sRGB && intent == 2);

    png_set_cLLI_fixed(p, i, 10000, 5000);
    CHECK("cLLI round trip", png_get_cLLI_fixed(p, i, &cll, &fall) == PNG_INFO_cLLI &&
        cll == 10000 && fall == 5000);
    reset_warnings();
    png_set_cLLI_fixed(p, i, 0x80000000U, 1);
    CHECK("cLLI over the limit on a read struct warns with the chunk name", warning_count == 1 &&
        strcmp(last_warning, "[00][00][00][00]: cLLI light level exceeds PNG limit") == 0);
    CHECK("cLLI keeps the old value", png_get_cLLI_fixed(p, i, &cll, &fall) != 0 && cll == 10000);

    png_set_mDCV_fixed(p, i, 31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000, 10000000, 1);
    CHECK("mDCV round trip", png_get_mDCV_fixed(p, i, &wx, &wy, &rx, &ry, &gx, &gy, &bx, &by,
        &max_dl, &min_dl) == PNG_INFO_mDCV && wx == 31270 && wy == 32900 && rx == 64000 &&
        by == 6000 && max_dl == 10000000 && min_dl == 1);
    png_set_mDCV_fixed(p, i, 31271, 32900, 64000, 33000, 30000, 60000, 15000, 6000, 1, 1);
    CHECK("mDCV keeps the standard's resolution", png_get_mDCV_fixed(p, i, &wx, NULL, NULL, NULL,
        NULL, NULL, NULL, NULL, NULL, NULL) != 0 && wx == 31270);
    reset_warnings();
    png_set_mDCV_fixed(p, i, -2, 0, 0, 0, 0, 0, 0, 0, 1, 1);
    CHECK("mDCV out of range warns and keeps the old value", warning_count == 1 &&
        strcmp(last_warning, "[00][00][00][00]: mDCV chromaticities outside representable range") == 0 &&
        png_get_mDCV_fixed(p, i, &wx, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL) != 0 &&
        wx == 31270);
    reset_warnings();
    png_set_mDCV_fixed(p, i, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000U, 1);
    CHECK("mDCV light level over the limit warns", warning_count == 1 &&
        strcmp(last_warning, "[00][00][00][00]: mDCV display light level exceeds PNG limit") == 0);
    png_destroy_read_struct(&p, &i, NULL);

    /* On a write struct the same mistakes are application errors. */
    p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    i = png_create_info_struct(p);
    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_set_cLLI_fixed(p, i, 0x80000000U, 1);
    CHECK("cLLI over the limit on a write struct is an error", rc == 1);
    png_set_benign_errors(p, 1);
    reset_warnings();
    png_set_cLLI_fixed(p, i, 0x80000000U, 1);
    CHECK("benign errors turn it into a warning", warning_count == 1 &&
        strcmp(last_warning, "cLLI light level exceeds PNG limit") == 0);
    png_destroy_write_struct(&p, &i);
}

static void check_icc_and_cicp(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_infop i = png_create_info_struct(p);
    png_byte profile[16] = { 0, 0, 0, 16, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12 };
    png_byte liar[12] = { 0, 0, 3, 0xe8, 1, 2, 3, 4, 5, 6, 7, 8 };
    png_charp name = NULL;
    png_bytep got = NULL;
    png_uint_32 len = 0;
    int comp = -1, rc;
    png_byte cp = 0, tf = 0, mc = 9, fr = 9;

    CHECK("iCCP is not valid before it is set", png_get_iCCP(p, i, &name, &comp, &got, &len) == 0);
    png_set_iCCP(p, i, "test", 0, profile, sizeof profile);
    CHECK("iCCP round trip", png_get_iCCP(p, i, &name, &comp, &got, &len) == PNG_INFO_iCCP &&
        strcmp(name, "test") == 0 && comp == 0 && len == 16 && got != NULL &&
        got[4] == 1 && got[15] == 12);
    CHECK("iCCP with NULL outputs", png_get_iCCP(p, i, NULL, NULL, &got, &len) == 0 &&
        png_get_iCCP(p, i, &name, NULL, &got, &len) == PNG_INFO_iCCP);

    /* The length reported is the one in the profile's own header. */
    png_set_iCCP(p, i, "liar", 0, liar, sizeof liar);
    CHECK("iCCP reports the length in the profile header", png_get_iCCP(p, i, &name, &comp,
        &got, &len) == PNG_INFO_iCCP && strcmp(name, "liar") == 0 && len == 1000);

    /* A getter's pointers handed back to the setter must survive. */
    png_set_iCCP(p, i, "again", 0, profile, sizeof profile);
    png_get_iCCP(p, i, &name, &comp, &got, &len);
    png_set_iCCP(p, i, name, comp, got, len);
    CHECK("iCCP getter to setter aliasing", png_get_iCCP(p, i, &name, &comp, &got, &len) ==
        PNG_INFO_iCCP && strcmp(name, "again") == 0 && len == 16 && got[15] == 12);
    CHECK("iCCP setter with NULL data is a no-op", (png_set_iCCP(p, i, NULL, 0, profile, 16),
        png_set_iCCP(p, i, "x", 0, NULL, 16), 1) &&
        png_get_iCCP(p, i, &name, &comp, &got, &len) == PNG_INFO_iCCP && strcmp(name, "again") == 0);

    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_set_iCCP(p, i, "bad", 1, profile, sizeof profile);
    CHECK("an unknown iCCP compression method is an application error", rc == 1);
    png_set_benign_errors(p, 1);
    reset_warnings();
    png_set_iCCP(p, i, "bad", 1, profile, sizeof profile);
    CHECK("benign errors turn it into a warning and store", warning_count == 1 &&
        strcmp(last_warning, "Invalid iCCP compression method") == 0 &&
        png_get_iCCP(p, i, &name, &comp, &got, &len) != 0 && strcmp(name, "bad") == 0);

    CHECK("cICP is not valid before it is set", png_get_cICP(p, i, &cp, &tf, &mc, &fr) == 0);
    png_set_cICP(p, i, 1, 13, 0, 1);
    CHECK("cICP round trip", png_get_cICP(p, i, &cp, &tf, &mc, &fr) == PNG_INFO_cICP &&
        cp == 1 && tf == 13 && mc == 0 && fr == 1);
    CHECK("cICP needs every output", png_get_cICP(p, i, &cp, &tf, &mc, NULL) == 0);
    png_destroy_read_struct(&p, &i, NULL);

    p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    i = png_create_info_struct(p);
    reset_warnings();
    png_set_cICP(p, i, 1, 13, 9, 1);
    CHECK("cICP with matrix coefficients warns and is not valid", warning_count == 1 &&
        strcmp(last_warning, "Invalid cICP matrix coefficients") == 0 &&
        png_get_cICP(p, i, &cp, &tf, &mc, &fr) == 0);
    png_destroy_read_struct(&p, &i, NULL);
}


static void check_text(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_infop i = png_create_info_struct(p);
    png_text in[3], extra[20], *got = NULL;
    int n = -1, k, rc;
    char key[20][16];

    memset(in, 0, sizeof in);
    in[0].compression = PNG_TEXT_COMPRESSION_NONE;
    in[0].key = "Title";
    in[0].text = "hello";
    in[1].compression = PNG_TEXT_COMPRESSION_zTXt;
    in[1].key = "Comment";
    in[1].text = "world";
    in[2].compression = PNG_ITXT_COMPRESSION_NONE;
    in[2].key = "Author";
    in[2].lang = "fr";
    in[2].lang_key = "Auteur";
    in[2].text = "bonjour";

    CHECK("get_text of an empty info", png_get_text(p, i, &got, &n) == 0 && n == 0);
    CHECK("get_text with a NULL count", png_get_text(p, i, &got, NULL) == 0);
    png_set_text(p, i, in, 3);
    CHECK("get_text returns the count", png_get_text(p, i, &got, &n) == 3 && n == 3 && got != NULL);
    CHECK("tEXt entry", got[0].compression == PNG_TEXT_COMPRESSION_NONE &&
        strcmp(got[0].key, "Title") == 0 && strcmp(got[0].text, "hello") == 0 &&
        got[0].text_length == 5 && got[0].itxt_length == 0);
    CHECK("zTXt entry", got[1].compression == PNG_TEXT_COMPRESSION_zTXt &&
        strcmp(got[1].key, "Comment") == 0 && got[1].text_length == 5);
    CHECK("iTXt entry", got[2].compression == PNG_ITXT_COMPRESSION_NONE &&
        strcmp(got[2].key, "Author") == 0 && strcmp(got[2].lang, "fr") == 0 &&
        strcmp(got[2].lang_key, "Auteur") == 0 && strcmp(got[2].text, "bonjour") == 0 &&
        got[2].text_length == 0 && got[2].itxt_length == 7);

    /* The array handed back to the setter: the entries double, intact. */
    png_set_text(p, i, got, n);
    CHECK("text getter to setter aliasing", png_get_text(p, i, &got, &n) == 6 &&
        strcmp(got[0].key, "Title") == 0 && strcmp(got[3].key, "Title") == 0 &&
        strcmp(got[5].lang_key, "Auteur") == 0 && strcmp(got[4].text, "world") == 0);

    /* Many entries make the array grow. */
    memset(extra, 0, sizeof extra);
    for (k = 0; k < 20; k++) {
        snprintf(key[k], sizeof key[k], "key%d", k);
        extra[k].compression = PNG_TEXT_COMPRESSION_NONE;
        extra[k].key = key[k];
        extra[k].text = "v";
    }
    png_set_text(p, i, extra, 20);
    CHECK("text array growth", png_get_text(p, i, &got, &n) == 26 &&
        strcmp(got[6].key, "key0") == 0 && strcmp(got[25].key, "key19") == 0 &&
        strcmp(got[0].key, "Title") == 0);

    /* The text table freed whole, then set again: the sequence of the class
     * of CVE-2016-10087 (a NULL dereference from a text array freed without
     * its count). It covers that class and does not reproduce the report. */
    png_free_data(p, i, PNG_FREE_TEXT, -1);
    CHECK("free_data of all text", png_get_text(p, i, &got, &n) == 0 && n == 0);

    /* Entries that are skipped or normalised. */
    memset(in, 0, sizeof in);
    in[0].compression = PNG_TEXT_COMPRESSION_zTXt;
    in[0].key = "empty";
    in[0].text = "";
    in[1].compression = PNG_ITXT_COMPRESSION_zTXt;
    in[1].key = "emptyi";
    in[1].text = NULL;
    in[2].compression = PNG_TEXT_COMPRESSION_NONE;
    in[2].key = NULL;
    png_set_text(p, i, in, 3);
    CHECK("a NULL key is skipped", png_get_text(p, i, &got, &n) == 2 && n == 2);
    CHECK("empty text is stored uncompressed", got[0].compression == PNG_TEXT_COMPRESSION_NONE &&
        got[0].text_length == 0 && got[1].compression == PNG_ITXT_COMPRESSION_NONE &&
        got[1].itxt_length == 0 && strcmp(got[1].text, "") == 0);

    reset_warnings();
    in[0].compression = 5;
    in[0].key = "bad";
    in[0].text = "x";
    png_set_text(p, i, in, 1);
    CHECK("an out-of-range compression warns and is skipped on a read struct", warning_count == 1 &&
        strcmp(last_warning, "[00][00][00][00]: text compression mode is out of range") == 0 &&
        png_get_text(p, i, &got, &n) == 2);
    CHECK("text setters of nothing are no-ops", (png_set_text(p, i, NULL, 1), png_set_text(p, i, in, 0),
        png_set_text(NULL, i, in, 1), png_set_text(p, NULL, in, 1), 1) &&
        png_get_text(p, i, &got, &n) == 2);
    png_destroy_read_struct(&p, &i, NULL);

    p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    i = png_create_info_struct(p);
    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_set_text(p, i, in, 1);
    CHECK("an out-of-range compression is an error on a write struct", rc == 1);
    png_destroy_write_struct(&p, &i);
}

static void check_exif_splt(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_infop i = png_create_info_struct(p);
    png_byte exif[6] = { 'M', 'M', 0, 42, 0, 8 }, *ge = NULL;
    png_uint_32 ne = 0;
    png_sPLT_entry ents[2] = { { 1, 2, 3, 4, 5 }, { 6, 7, 8, 9, 10 } };
    png_sPLT_t pal[2], *gp = NULL;
    int rc;

    CHECK("eXIf is not valid before it is set", png_get_eXIf_1(p, i, &ne, &ge) == 0);
    png_set_eXIf_1(p, i, 6, exif);
    CHECK("eXIf round trip", png_get_eXIf_1(p, i, &ne, &ge) == PNG_INFO_eXIf && ne == 6 &&
        ge != NULL && ge[0] == 'M' && ge[3] == 42 && ge[5] == 8 && ge != exif);
    CHECK("eXIf is valid", png_get_valid(p, i, PNG_INFO_eXIf) == PNG_INFO_eXIf);
    png_set_eXIf_1(p, i, ne, ge);
    CHECK("eXIf getter to setter aliasing", png_get_eXIf_1(p, i, &ne, &ge) == PNG_INFO_eXIf &&
        ne == 6 && ge[3] == 42);
    png_set_eXIf_1(p, i, 6, NULL);
    CHECK("eXIf with NULL data keeps the value", png_get_eXIf_1(p, i, &ne, &ge) != 0);
    png_free_data(p, i, PNG_FREE_EXIF, 0);
    CHECK("free_data of eXIf", png_get_eXIf_1(p, i, &ne, &ge) == 0 &&
        png_get_valid(p, i, PNG_INFO_eXIf) == 0);

    CHECK("no sPLT palettes yet", png_get_sPLT(p, i, &gp) == 0 && gp == NULL);
    memset(pal, 0, sizeof pal);
    pal[0].name = "first";
    pal[0].depth = 8;
    pal[0].entries = ents;
    pal[0].nentries = 2;
    png_set_sPLT(p, i, pal, 1);
    CHECK("sPLT round trip", png_get_sPLT(p, i, &gp) == 1 && gp != NULL &&
        strcmp(gp[0].name, "first") == 0 && gp[0].depth == 8 && gp[0].nentries == 2 &&
        gp[0].entries[0].red == 1 && gp[0].entries[1].frequency == 10 && gp[0].entries != ents);
    CHECK("sPLT is valid", png_get_valid(p, i, PNG_INFO_sPLT) == PNG_INFO_sPLT);
    pal[0].name = "second";
    pal[0].depth = 16;
    png_set_sPLT(p, i, pal, 1);
    CHECK("a second sPLT is added", png_get_sPLT(p, i, &gp) == 2 &&
        strcmp(gp[0].name, "first") == 0 && strcmp(gp[1].name, "second") == 0 && gp[1].depth == 16);
    png_set_sPLT(p, i, gp, 2);
    CHECK("sPLT getter to setter aliasing", png_get_sPLT(p, i, &gp) == 4 &&
        strcmp(gp[2].name, "first") == 0 && strcmp(gp[3].name, "second") == 0 &&
        gp[3].entries[1].frequency == 10);

    pal[0].name = NULL;
    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_set_sPLT(p, i, pal, 1);
    CHECK("an sPLT without a name is an application error", rc == 1);
    pal[0].name = "empty";
    pal[0].nentries = 0;
    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_set_sPLT(p, i, pal, 1);
    CHECK("an sPLT without entries is an internal error", rc == 1);

    png_free_data(p, i, PNG_FREE_SPLT, -1);
    png_set_benign_errors(p, 1);
    pal[0].name = "bad";
    pal[0].nentries = 2;
    pal[0].entries = NULL;
    reset_warnings();
    png_set_sPLT(p, i, pal, 1);
    CHECK("a skipped sPLT is reported once, not as out of memory", warning_count == 1 &&
        strcmp(first_warning, "png_set_sPLT: invalid sPLT") == 0);
    CHECK("free_data of all sPLT", png_get_sPLT(p, i, &gp) == 0 && png_get_valid(p, i, PNG_INFO_sPLT) == 0);
    CHECK("sPLT setters of nothing are no-ops", (png_set_sPLT(p, i, NULL, 1), png_set_sPLT(p, i, pal, 0), 1) &&
        png_get_sPLT(p, i, &gp) == 0);
    png_destroy_read_struct(&p, &i, NULL);
}

/* A zero length is not a failure to allocate: glibc's malloc(0) returns a
 * block, so upstream's png_malloc_warn does not warn. */
static void check_zero_length(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_infop i = png_create_info_struct(p);
    png_byte buf[16] = { 0 }, *got = NULL;
    png_uint_32 n = 99;
    png_charp name = NULL;
    int comp = -1;

    reset_warnings();
    png_set_eXIf_1(p, i, 0, buf);
    CHECK("eXIf of length 0 is stored without a warning", warning_count == 0 &&
        png_get_eXIf_1(p, i, &n, &got) == PNG_INFO_eXIf && n == 0);
    png_set_iCCP(p, i, "zero", 0, buf, 0);
    CHECK("iCCP of length 0 is stored without a warning", warning_count == 0 &&
        png_get_iCCP(p, i, &name, &comp, &got, &n) == PNG_INFO_iCCP);
    {
        png_voidp z = png_malloc(p, 0);
        CHECK("png_malloc of 0 bytes returns a block", z != NULL);
        png_free(p, z);
    }
    png_destroy_read_struct(&p, &i, NULL);
}

/* png_calloc, png_malloc_warn and the _default forms, which also have to
 * behave on libpng 1.6.59. */
static void check_malloc_family(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_voidp a, d;
    png_bytep c;
    size_t k;
    int zero = 1;

    a = png_malloc_warn(p, 32);
    CHECK("png_malloc_warn returns a block", a != NULL);
    png_free(p, a);
    CHECK("png_malloc_warn of a NULL struct is NULL", png_malloc_warn(NULL, 8) == NULL);
    c = png_calloc(p, 64);
    for (k = 0; c != NULL && k < 64; k++)
        if (c[k] != 0) zero = 0;
    CHECK("png_calloc returns zeroed memory", c != NULL && zero);
    png_free(p, c);
    CHECK("png_calloc of a NULL struct is NULL", png_calloc(NULL, 8) == NULL);
    d = png_malloc_default(p, 16);
    CHECK("png_malloc_default returns a block", d != NULL);
    png_free_default(p, d);
    CHECK("png_malloc_default of a NULL struct is NULL", png_malloc_default(NULL, 8) == NULL);
    png_free_default(p, NULL);
    png_destroy_read_struct(&p, NULL, NULL);
}

static void check_unknown_chunks(void)
{
    png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_infop wi = png_create_info_struct(w);
    png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_infop ri = png_create_info_struct(r);
    png_unknown_chunk in[3], *got = NULL;
    png_byte data[3] = { 1, 2, 3 };
    int n, rc;

    memset(in, 0, sizeof in);
    memcpy(in[0].name, "vpAg", 5);
    in[0].data = data;
    in[0].size = 3;
    in[0].location = PNG_AFTER_IDAT;
    memcpy(in[1].name, "prVt", 5);
    in[1].data = NULL;
    in[1].size = 0;
    in[1].location = PNG_HAVE_IHDR | PNG_HAVE_PLTE;
    CHECK("no unknown chunks yet", png_get_unknown_chunks(w, wi, &got) == 0 && got == NULL);
    png_set_unknown_chunks(w, wi, in, 2);
    n = png_get_unknown_chunks(w, wi, &got);
    CHECK("unknown chunks round trip", n == 2 && got != NULL &&
        strcmp((char *)got[0].name, "vpAg") == 0 && got[0].size == 3 &&
        got[0].data != data && got[0].data[0] == 1 && got[0].data[2] == 3 &&
        got[0].location == PNG_AFTER_IDAT);
    CHECK("an empty chunk has no data", strcmp((char *)got[1].name, "prVt") == 0 &&
        got[1].size == 0 && got[1].data == NULL);
    CHECK("several locations reduce to one", got[1].location == PNG_HAVE_PLTE);
    png_set_unknown_chunks(w, wi, got, n);
    CHECK("unknown chunks getter to setter aliasing", png_get_unknown_chunks(w, wi, &got) == 4 &&
        strcmp((char *)got[2].name, "vpAg") == 0 && got[2].data[1] == 2 && got[3].size == 0);

    in[2] = in[0];
    in[2].location = 0;
    rc = setjmp(png_jmpbuf(w));
    if (rc == 0)
        png_set_unknown_chunks(w, wi, &in[2], 1);
    CHECK("no location on a write struct is an error", rc == 1);
    rc = setjmp(png_jmpbuf(r));
    if (rc == 0)
        png_set_unknown_chunks(r, ri, &in[2], 1);
    CHECK("no location on a read struct is an error", rc == 1);
    png_free_data(w, wi, PNG_FREE_UNKN, -1);
    CHECK("free_data of unknown chunks", png_get_unknown_chunks(w, wi, &got) == 0);
    CHECK("unknown chunk setters of nothing are no-ops", (png_set_unknown_chunks(w, wi, NULL, 1),
        png_set_unknown_chunks(w, wi, in, 0), 1) && png_get_unknown_chunks(w, wi, &got) == 0);
    png_destroy_write_struct(&w, &wi);
    png_destroy_read_struct(&r, &ri, NULL);
}

static int user_chunk_token;

static int user_chunk(png_structp png_ptr, png_unknown_chunkp chunk)
{
    (void)png_ptr; (void)chunk;
    return 1;
}

static void check_keep_and_alloc(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_byte list[10] = { 'v', 'p', 'A', 'g', 0, 's', 'T', 'E', 'R', 0 };
    void *m;
    int rc;

    png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_ALWAYS, NULL, 0);
    png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_NEVER, list, 2);
    png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_AS_DEFAULT, list, 1);
    png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_IF_SAFE, NULL, -1);
    CHECK("keep_unknown_chunks accepts valid arguments", 1);
    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_set_keep_unknown_chunks(p, 9, NULL, 0);
    CHECK("an invalid keep value is an application error", rc == 1);
    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_ALWAYS, NULL, 3);
    CHECK("a chunk count without a list is an application error", rc == 1);
    /* More than UINT_MAX / 5 records in all is refused before the list is
       read: the list here is one record long. */
    rc = setjmp(png_jmpbuf(p));
    if (rc == 0)
        png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_ALWAYS, (png_const_bytep)"vpAg", 900000000);
    CHECK("more than UINT_MAX / 5 chunks is an application error", rc == 1);
    png_set_keep_unknown_chunks(NULL, PNG_HANDLE_CHUNK_ALWAYS, NULL, 0);

    CHECK("user chunk ptr starts NULL", png_get_user_chunk_ptr(p) == NULL && png_get_user_chunk_ptr(NULL) == NULL);
    png_set_read_user_chunk_fn(p, &user_chunk_token, user_chunk);
    CHECK("user chunk ptr round trip", png_get_user_chunk_ptr(p) == &user_chunk_token);
    png_set_read_user_chunk_fn(NULL, NULL, NULL);

    m = png_malloc(p, 100);
    CHECK("png_malloc returns writable memory", m != NULL && (memset(m, 7, 100), 1));
    png_free(p, m);
    CHECK("png_malloc of a NULL struct is NULL", png_malloc(NULL, 10) == NULL);
    png_free(p, NULL);
    png_free(NULL, NULL);
    CHECK("png_free of NULL is a no-op", 1);
    png_destroy_read_struct(&p, NULL, NULL);
}


/* Run `stmt`, which may call the error handler; rc is 0 or the jump value. */
#define TRY(rc, stmt) do { \
    jump_armed = 1; \
    (rc) = setjmp(app_jmp); \
    if ((rc) == 0) { stmt; } \
    jump_armed = 0; \
} while (0)

static void status_cb(png_structp png_ptr, png_uint_32 row, int pass)
{
    (void)png_ptr; (void)row; (void)pass;
}

static void transform_cb(png_structp png_ptr, png_row_infop row_info, png_bytep data)
{
    (void)png_ptr; (void)row_info; (void)data;
}

static void check_byte_helpers(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_infop i = png_create_info_struct(p);
    png_byte b[4] = { 9, 9, 9, 9 };
    png_byte max31[4] = { 0x7f, 0xff, 0xff, 0xff }, over[4] = { 0x80, 0, 0, 0 };
    png_time t = { 2026, 11, 4, 23, 59, 60 };
    png_time jan = { 1999, 1, 31, 0, 0, 0 };
    png_time bad_year = { 10000, 1, 1, 0, 0, 0 }, bad_month = { 2026, 0, 1, 0, 0, 0 };
    char out[29];
    int rc;

    png_save_uint_32(b, 0x12345678);
    CHECK("save_uint_32 is big-endian", b[0] == 0x12 && b[1] == 0x34 && b[2] == 0x56 && b[3] == 0x78);
    png_save_uint_32(b, 0);
    CHECK("save_uint_32 of 0", b[0] == 0 && b[1] == 0 && b[2] == 0 && b[3] == 0);

    CHECK("get_uint_31 of the largest value", png_get_uint_31(p, max31) == 0x7fffffffU);
    TRY(rc, png_get_uint_31(p, over));
    CHECK("get_uint_31 refuses 32-bit values", rc == 7 &&
        strcmp(last_error, "PNG unsigned integer out of range") == 0);

    memset(out, 'x', sizeof out);
    CHECK("rfc1123 of a date", png_convert_to_rfc1123_buffer(out, &t) == 1 &&
        strcmp(out, "4 Nov 2026 23:59:60 +0000") == 0);
    CHECK("rfc1123 writes only the text and its NUL", out[25] == 0 && out[26] == 'x' && out[28] == 'x');
    CHECK("rfc1123 pads time fields, not the day", png_convert_to_rfc1123_buffer(out, &jan) == 1 &&
        strcmp(out, "31 Jan 1999 00:00:00 +0000") == 0);
    memset(out, 'x', sizeof out);
    CHECK("rfc1123 refuses a year over 9999", png_convert_to_rfc1123_buffer(out, &bad_year) == 0 && out[0] == 'x');
    CHECK("rfc1123 refuses month 0", png_convert_to_rfc1123_buffer(out, &bad_month) == 0 && out[0] == 'x');
    CHECK("rfc1123 of a NULL buffer", png_convert_to_rfc1123_buffer(NULL, &t) == 0);

    CHECK("get_rows is NULL before any rows", png_get_rows(p, i) == NULL &&
        png_get_rows(NULL, i) == NULL && png_get_rows(p, NULL) == NULL);
    png_destroy_read_struct(&p, &i, NULL);
}

static void check_callbacks_and_gamma(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    int rc;

    png_set_read_status_fn(p, status_cb);
    png_set_read_status_fn(p, NULL);
    png_set_write_status_fn(w, status_cb);
    png_set_write_status_fn(w, NULL);
    png_set_read_user_transform_fn(p, transform_cb);
    png_set_write_user_transform_fn(w, transform_cb);
    png_set_text_compression_strategy(w, 1);
    png_set_text_compression_strategy(NULL, 1);
    png_set_read_status_fn(NULL, status_cb);
    png_set_write_status_fn(NULL, status_cb);
    png_set_write_user_transform_fn(NULL, transform_cb);
    CHECK("the hooks are accepted, and NULL structs ignored", 1);

    CHECK("interlace handling is one pass before a header", png_set_interlace_handling(p) == 1 &&
        png_set_interlace_handling(w) == 1 && png_set_interlace_handling(NULL) == 1);

    reset_warnings();
    png_set_gamma(p, 2.2, 0.45455);
    png_set_gamma(p, PNG_DEFAULT_sRGB, PNG_DEFAULT_sRGB);
    png_set_gamma(p, PNG_GAMMA_MAC_18, PNG_GAMMA_MAC_18);
    png_set_gamma(p, 220000, 45455);
    CHECK("valid gammas raise nothing", warning_count == 0);
    png_set_gamma(NULL, 2.2, 0.45455);
    CHECK("gamma of a NULL struct is ignored", 1);

    TRY(rc, png_set_gamma(p, 2.2, 0.0));
    CHECK("a file gamma of 0 is an application error", rc == 7 &&
        strcmp(last_error, "invalid file gamma in png_set_gamma") == 0);
    TRY(rc, png_set_gamma(p, 1e10, 1.0));
    CHECK("a gamma that overflows fixed point is an error", rc == 7 &&
        strcmp(last_error, "fixed point overflow in gamma value") == 0);

    reset_warnings();
    png_set_gamma(p, 0.0001, 0.45455);
    CHECK("a gamma libpng cannot process warns and is dropped", warning_count == 1 &&
        strcmp(last_warning, "gamma out of supported range") == 0);

    png_set_benign_errors(p, 1);
    reset_warnings();
    png_set_gamma(p, 2.2, -5.0);
    CHECK("with benign errors an invalid gamma warns twice", warning_count == 2 &&
        strcmp(first_warning, "invalid file gamma in png_set_gamma") == 0 &&
        strcmp(last_warning, "gamma out of supported range") == 0);
    png_destroy_read_struct(&p, NULL, NULL);
    png_destroy_write_struct(&w, NULL);
}

/* Bytes the allocator has handed out and not got back. Only the glibc heap
 * is counted, so under a preloaded allocator this reads a constant and the
 * leak checks below cannot fail; run them in plain mode to see them work. */
static size_t heap_in_use(void)
{
    return mallinfo2().uordblks;
}

static void check_calibration(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_infop i = png_create_info_struct(p);
    png_infop wi = png_create_info_struct(w);
    char one[] = "1.5", two[] = "-2e3", bad[] = "x";
    png_charp params[2] = { one, two }, *gparams = NULL, purpose = NULL, units = NULL;
    png_int_32 x0 = 0, x1 = 0;
    int type = -1, nparams = -1, unit = 0, rc;
    double width = 0, height = 0;

    CHECK("pCAL is not valid before it is set", png_get_pCAL(p, i, &purpose, &x0, &x1, &type,
        &nparams, &units, &gparams) == 0 && png_get_valid(p, i, PNG_INFO_pCAL) == 0);
    png_set_pCAL(p, i, "scale", -5, 7, 2, 2, "mm", params);
    CHECK("pCAL round trip", png_get_pCAL(p, i, &purpose, &x0, &x1, &type, &nparams, &units,
        &gparams) == PNG_INFO_pCAL && strcmp(purpose, "scale") == 0 && x0 == -5 && x1 == 7 &&
        type == 2 && nparams == 2 && strcmp(units, "mm") == 0 && gparams != NULL &&
        strcmp(gparams[0], "1.5") == 0 && strcmp(gparams[1], "-2e3") == 0);
    CHECK("pCAL parameter table ends with NULL", gparams[2] == NULL);
    CHECK("pCAL is a copy", gparams[0] != one && gparams[1] != two);
    CHECK("pCAL is valid", png_get_valid(p, i, PNG_INFO_pCAL) == PNG_INFO_pCAL);
    CHECK("pCAL with a NULL output", png_get_pCAL(p, i, &purpose, &x0, &x1, &type, &nparams,
        &units, NULL) == 0);

    png_set_pCAL(p, i, purpose, x0, x1, type, nparams, units, gparams);
    CHECK("pCAL getter to setter aliasing", png_get_pCAL(p, i, &purpose, &x0, &x1, &type,
        &nparams, &units, &gparams) == PNG_INFO_pCAL && strcmp(purpose, "scale") == 0 &&
        x0 == -5 && x1 == 7 && type == 2 && nparams == 2 && strcmp(units, "mm") == 0 &&
        strcmp(gparams[0], "1.5") == 0 && strcmp(gparams[1], "-2e3") == 0 && gparams[2] == NULL);

    png_set_pCAL(p, i, "plain", 0, 1, 0, 0, "u", NULL);
    CHECK("pCAL without parameters", png_get_pCAL(p, i, &purpose, &x0, &x1, &type, &nparams,
        &units, &gparams) == PNG_INFO_pCAL && strcmp(purpose, "plain") == 0 && nparams == 0 &&
        gparams != NULL && gparams[0] == NULL);

    reset_warnings();
    png_set_pCAL(p, i, "x", 0, 1, 4, 0, "u", NULL);
    CHECK("a pCAL type of 4 warns when reading", warning_count == 1 &&
        strstr(last_warning, "Invalid pCAL equation type") != NULL);
    reset_warnings();
    png_set_pCAL(p, i, "x", 0, 1, 0, 256, "u", params);
    CHECK("a pCAL count of 256 warns when reading", warning_count == 1 &&
        strstr(last_warning, "Invalid pCAL parameter count") != NULL);
    reset_warnings();
    png_set_pCAL(p, i, "x", 0, 1, 0, -1, "u", params);
    CHECK("a negative pCAL count warns when reading", warning_count == 1 &&
        strstr(last_warning, "Invalid pCAL parameter count") != NULL);
    reset_warnings();
    png_set_pCAL(p, i, "x", 9, 1, 300, 1, "u", params);
    CHECK("the pCAL type is judged before the count", warning_count == 1 &&
        strstr(last_warning, "Invalid pCAL equation type") != NULL);
    params[1] = bad;
    reset_warnings();
    png_set_pCAL(p, i, "x", 0, 1, 0, 2, "u", params);
    CHECK("a bad pCAL parameter warns when reading", warning_count == 1 &&
        strstr(last_warning, "Invalid format for pCAL parameter") != NULL);
    params[1] = NULL;
    reset_warnings();
    png_set_pCAL(p, i, "x", 0, 1, 0, 2, "u", params);
    CHECK("a NULL pCAL parameter warns when reading", warning_count == 1 &&
        strstr(last_warning, "Invalid format for pCAL parameter") != NULL);
    CHECK("refused pCAL calls keep the stored value", png_get_pCAL(p, i, &purpose, &x0, &x1,
        &type, &nparams, &units, &gparams) == PNG_INFO_pCAL && strcmp(purpose, "plain") == 0);
    reset_warnings();
    png_set_pCAL(p, i, NULL, 0, 1, 0, 0, "u", NULL);
    png_set_pCAL(p, i, "x", 0, 1, 0, 0, NULL, NULL);
    png_set_pCAL(p, i, "x", 0, 1, 0, 1, "u", NULL);
    CHECK("pCAL with NULL arguments is silent", warning_count == 0 && png_get_pCAL(p, i,
        &purpose, &x0, &x1, &type, &nparams, &units, &gparams) == PNG_INFO_pCAL &&
        strcmp(purpose, "plain") == 0);
    TRY(rc, png_set_pCAL(w, wi, "x", 0, 1, 4, 0, "u", NULL));
    CHECK("a pCAL type of 4 is an application error when writing", rc == 7 &&
        strcmp(last_error, "Invalid pCAL equation type") == 0);
    png_free_data(p, i, PNG_FREE_PCAL, -1);
    CHECK("free_data of pCAL", png_get_valid(p, i, PNG_INFO_pCAL) == 0 && png_get_pCAL(p, i,
        &purpose, &x0, &x1, &type, &nparams, &units, &gparams) == 0);

    CHECK("sCAL is not valid before it is set", png_get_sCAL(p, i, &unit, &width, &height) == 0 &&
        png_get_valid(p, i, PNG_INFO_sCAL) == 0);
    png_set_sCAL(p, i, 1, 2.5, 0.125);
    CHECK("sCAL round trip", png_get_sCAL(p, i, &unit, &width, &height) == PNG_INFO_sCAL &&
        unit == 1 && width == 2.5 && height == 0.125);
    CHECK("sCAL is valid", png_get_valid(p, i, PNG_INFO_sCAL) == PNG_INFO_sCAL);
    png_set_sCAL(p, i, 2, 12345.6789, 0.00012345678);
    CHECK("sCAL keeps five significant digits", png_get_sCAL(p, i, &unit, &width, &height) ==
        PNG_INFO_sCAL && unit == 2 && width == 12346.0 && height > 1.2345e-4 && height < 1.2347e-4);
    png_set_sCAL(p, i, 1, 1e100, 1e-100);
    CHECK("sCAL with extreme magnitudes", png_get_sCAL(p, i, &unit, &width, &height) ==
        PNG_INFO_sCAL && width == 1e100 && height == 1e-100);

    reset_warnings();
    png_set_sCAL(p, i, 1, 0.0, 1.0);
    CHECK("a zero sCAL width is ignored with a warning", warning_count == 1 &&
        strcmp(last_warning, "Invalid sCAL width ignored") == 0);
    reset_warnings();
    png_set_sCAL(p, i, 1, 1.0, -1.0);
    CHECK("a negative sCAL height is ignored with a warning", warning_count == 1 &&
        strcmp(last_warning, "Invalid sCAL height ignored") == 0);
    reset_warnings();
    png_set_sCAL(p, i, 1, -1.0, -1.0);
    CHECK("the sCAL width is judged before the height", warning_count == 1 &&
        strcmp(last_warning, "Invalid sCAL width ignored") == 0);
    CHECK("ignored sCAL calls keep the stored value", png_get_sCAL(p, i, &unit, &width, &height) ==
        PNG_INFO_sCAL && width == 1e100);
    TRY(rc, png_set_sCAL(p, i, 3, 1.0, 1.0));
    CHECK("an sCAL unit of 3 is an error", rc == 7 && strcmp(last_error, "Invalid sCAL unit") == 0);
    TRY(rc, png_set_sCAL(p, i, 0, 1.0, 1.0));
    CHECK("an sCAL unit of 0 is an error", rc == 7 && strcmp(last_error, "Invalid sCAL unit") == 0);
    CHECK("a refused sCAL unit keeps the stored value", png_get_sCAL(p, i, &unit, &width,
        &height) == PNG_INFO_sCAL && unit == 1 && width == 1e100);
    TRY(rc, png_set_sCAL(p, i, 1, 1.0 / 0.0, 1.0));
    CHECK("an infinite sCAL width is an error", rc == 7 && strcmp(last_error, "Invalid sCAL width") == 0);
    png_set_sCAL(p, i, 1, 0.0 / 0.0, 3.0);
    CHECK("a NaN sCAL width is stored as zero", png_get_sCAL(p, i, &unit, &width, &height) ==
        PNG_INFO_sCAL && width == 0.0 && height == 3.0);
    CHECK("sCAL of NULL pointers is a no-op", (png_set_sCAL(NULL, i, 1, 1.0, 1.0),
        png_set_sCAL(p, NULL, 1, 1.0, 1.0), 1) && png_get_sCAL(NULL, i, &unit, &width, &height) == 0 &&
        png_get_sCAL(p, NULL, &unit, &width, &height) == 0);
    png_free_data(p, i, PNG_FREE_SCAL, -1);
    CHECK("free_data of sCAL", png_get_valid(p, i, PNG_INFO_sCAL) == 0 &&
        png_get_sCAL(p, i, &unit, &width, &height) == 0);

    {
        size_t before, after;
        int n;
        char *bad_params[2] = { one, bad };

        /* An error raised by a setter jumps out of it, so it must not leave
         * the setter's own allocations behind. */
        TRY(rc, png_set_sCAL(w, wi, 3, 1.0, 1.0));
        TRY(rc, png_set_pCAL(w, wi, "x", 0, 1, 0, 2, "u", bad_params));
        before = heap_in_use();
        for (n = 0; n < 2000; n++) {
            TRY(rc, png_set_sCAL(w, wi, 3, 1.0, 1.0));
            TRY(rc, png_set_pCAL(w, wi, "x", 0, 1, 0, 2, "u", bad_params));
        }
        after = heap_in_use();
        CHECK("a refused sCAL and pCAL leave nothing allocated", rc == 7 && after <= before + 4096);
    }

    png_destroy_read_struct(&p, &i, NULL);
    png_destroy_write_struct(&w, &wi);
}

/* A write struct treats the application's mistakes as warnings in a release
 * build (PNG_FLAG_APP_WARNINGS_WARN), as a read struct does. */
static void check_write_app_warnings(void)
{
    png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_infop wi = png_create_info_struct(w);
    png_byte data[1] = { 0 };
    png_unknown_chunk uc;
    int rc;

    memset(&uc, 0, sizeof uc);
    memcpy(uc.name, "vpAg", 5);
    uc.data = data;
    uc.size = 1;
    uc.location = 0;
    reset_warnings();
    TRY(rc, png_set_unknown_chunks(w, wi, &uc, 1));
    /* The mistake is a warning; a struct that has written nothing then has
     * no location to fall back on, which is an error. */
    CHECK("a bad unknown-chunk location on a write struct warns first", rc == 7 &&
        warning_count == 1 && strstr(first_warning, "expects a valid location") != NULL &&
        strstr(last_error, "invalid location in png_set_unknown_chunks") != NULL);
    png_destroy_write_struct(&w, &wi);
}

/* Location 0 on a write struct that has written its header falls back to the
 * places written so far, reduced to the latest: PNG_HAVE_IHDR after a gray
 * header, PNG_HAVE_PLTE after a palette. Returns the stored location, or -1
 * when the call did not warn once and store exactly one chunk. */
static int unknown_location_after_header(int color_type)
{
    png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_infop wi = png_create_info_struct(w);
    png_color palette[1] = { { 0, 0, 0 } };
    png_byte data[1] = { 0 };
    png_unknown_chunk uc;
    png_unknown_chunkp got = NULL;
    int rc, n = 0, location = -1;

    png_set_write_fn(w, NULL, noop_write, NULL);
    png_set_IHDR(w, wi, 1, 1, 8, color_type, PNG_INTERLACE_NONE,
        PNG_COMPRESSION_TYPE_BASE, PNG_FILTER_TYPE_BASE);
    if (color_type == PNG_COLOR_TYPE_PALETTE)
        png_set_PLTE(w, wi, palette, 1);
    memset(&uc, 0, sizeof uc);
    memcpy(uc.name, "vpAg", 5);
    uc.data = data;
    uc.size = 1;
    uc.location = 0;
    TRY(rc, png_write_info(w, wi));
    if (rc == 0) {
        reset_warnings();
        TRY(rc, png_set_unknown_chunks(w, wi, &uc, 1));
        if (rc == 0)
            n = png_get_unknown_chunks(w, wi, &got);
        if (rc == 0 && n == 1 && got != NULL && warning_count == 1 &&
            strstr(first_warning, "png_set_unknown_chunks now expects a valid location") != NULL)
            location = got[0].location;
    }
    png_destroy_write_struct(&w, &wi);
    return location;
}

static void check_unknown_location_fallback(void)
{
    CHECK("no location after the header falls back to PNG_HAVE_IHDR",
        unknown_location_after_header(PNG_COLOR_TYPE_GRAY) == PNG_HAVE_IHDR);
    CHECK("no location after a palette falls back to PNG_HAVE_PLTE",
        unknown_location_after_header(PNG_COLOR_TYPE_PALETTE) == PNG_HAVE_PLTE);
}

/* The stream written by buf_write is read back by buf_read. */
static png_byte stream[4096];
static size_t stream_len, stream_pos;

static void buf_write(png_structp png_ptr, png_bytep data, size_t length)
{
    (void)png_ptr;
    if (stream_len + length <= sizeof stream)
        memcpy(stream + stream_len, data, length);
    stream_len += length;
}

static void buf_flush(png_structp png_ptr)
{
    (void)png_ptr;
}

static void buf_read(png_structp png_ptr, png_bytep data, size_t length)
{
    if (stream_pos + length > stream_len)
        png_error(png_ptr, "short read");
    memcpy(data, stream + stream_pos, length);
    stream_pos += length;
}

/* An unknown chunk that is critical (an upper-case first letter) cannot be
 * skipped: the decoder does not know what it means. */
static void check_unknown_critical_chunk(void)
{
    png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_infop wi = png_create_info_struct(w);
    png_structp r;
    png_infop ri;
    png_byte payload[1] = { 7 }, row[1] = { 0 };
    int rc;

    stream_len = stream_pos = 0;
    png_set_write_fn(w, NULL, buf_write, buf_flush);
    png_set_IHDR(w, wi, 1, 1, 8, PNG_COLOR_TYPE_GRAY, PNG_INTERLACE_NONE,
        PNG_COMPRESSION_TYPE_BASE, PNG_FILTER_TYPE_BASE);
    TRY(rc, (png_write_info(w, wi), png_write_chunk(w, (png_const_bytep)"ABCD", payload, 1),
        png_write_row(w, row), png_write_end(w, wi)));
    CHECK("a stream with a critical unknown chunk is written", rc == 0 && stream_len > 40);
    png_destroy_write_struct(&w, &wi);

    r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    ri = png_create_info_struct(r);
    png_set_read_fn(r, NULL, buf_read);
    TRY(rc, png_read_info(r, ri));
    CHECK("an unknown critical chunk is an error when reading", rc == 7 &&
        strstr(last_error, "ABCD: unhandled critical chunk") != NULL);
    png_destroy_read_struct(&r, &ri, NULL);
}

/* A 1x1 image of `color_type` (palette or RGB) with a PLTE and a tEXt
 * chunk, written into `stream` by a writer given the CRC actions. */
static int write_crc_image(int color_type, int crit, int ancil)
{
    png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_infop wi = png_create_info_struct(w);
    png_color pal[1] = { { 1, 2, 3 } };
    png_text text;
    png_byte row[3] = { 0, 0, 0 };
    char key[] = "k", value[] = "v";
    int rc;

    memset(&text, 0, sizeof text);
    text.compression = PNG_TEXT_COMPRESSION_NONE;
    text.key = key;
    text.text = value;
    stream_len = stream_pos = 0;
    png_set_write_fn(w, NULL, buf_write, buf_flush);
    png_set_crc_action(w, crit, ancil);
    png_set_IHDR(w, wi, 1, 1, 8, color_type, PNG_INTERLACE_NONE,
        PNG_COMPRESSION_TYPE_BASE, PNG_FILTER_TYPE_BASE);
    png_set_PLTE(w, wi, pal, 1);
    png_set_text(w, wi, &text, 1);
    TRY(rc, (png_write_info(w, wi), png_write_row(w, row), png_write_end(w, wi)));
    png_destroy_write_struct(&w, &wi);
    return rc == 0 && stream_len <= sizeof stream;
}

/* The stored CRC of the chunk `name`, or NULL when there is none. */
static png_bytep find_crc(const char *name)
{
    size_t at = 8;

    while (at + 12 <= stream_len) {
        png_uint_32 len = png_get_uint_32(stream + at);
        if (at + 12 + len > stream_len)
            return NULL;
        if (memcmp(stream + at + 4, name, 4) == 0)
            return stream + at + 8 + len;
        at += 12 + len;
    }
    return NULL;
}

/* Flip a bit of the stored CRC of the chunk `name`; 0 when there is none. */
static int break_crc(const char *name)
{
    png_bytep crc = find_crc(name);

    if (crc == NULL)
        return 0;
    crc[3] ^= 1;
    return 1;
}

/* Read `stream` whole under the CRC actions: 'u' when the chunk `name`
 * gives no CRC message, 'w' for one "NAME: CRC error" warning, 'e' for that
 * error; '?' for anything else. */
/* When the reader asks for the 4 bytes at `switch_at` (a chunk's stored
 * CRC), the callback calls png_set_crc_action with the switch actions
 * first; SIZE_MAX switches nothing. */
static size_t switch_at = (size_t)-1;
static int switch_crit, switch_ancil, switched;

static void switching_read(png_structp png_ptr, png_bytep data, size_t length)
{
    if (stream_pos == switch_at && length == 4) {
        png_set_crc_action(png_ptr, switch_crit, switch_ancil);
        switched++;
    }
    buf_read(png_ptr, data, length);
}

static char read_crc_case(const char *name, int crit, int ancil)
{
    png_structp r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_infop ri = png_create_info_struct(r);
    png_byte row[4];
    char want[32];
    char got = '?';
    int rc;

    snprintf(want, sizeof want, "%s: CRC error", name);
    stream_pos = 0;
    reset_warnings();
    last_error[0] = 0;
    switched = 0;
    png_set_read_fn(r, NULL, switching_read);
    png_set_crc_action(r, crit, ancil);
    TRY(rc, (png_read_info(r, ri), png_read_row(r, row, NULL), png_read_end(r, ri)));
    if (rc == 7 && strcmp(last_error, want) == 0 && warning_count == 0)
        got = 'e';
    else if (rc == 0 && warning_count == 1 && strcmp(last_warning, want) == 0)
        got = 'w';
    else if (rc == 0 && warning_count == 0)
        got = 'u';
    png_destroy_read_struct(&r, &ri, NULL);
    return got;
}

/* A bad CRC under every pair of png_set_crc_action settings: a tEXt chunk
 * (ancillary); IHDR, IDAT and PLTE in a palette image (critical); and PLTE
 * in an RGB image and IEND, critical chunks handled as ancillary unless the
 * critical CRC is ignored. A writer given the actions writes a CRC of 0 for
 * the chunks whose CRC they ignore. */
static void check_crc_policy(void)
{
    enum { CRITICAL, ANCILLARY, AS_ANCILLARY };
    static const int crits[3] = { PNG_CRC_ERROR_QUIT, PNG_CRC_WARN_USE, PNG_CRC_QUIET_USE };
    static const int ancils[4] = { PNG_CRC_WARN_DISCARD, PNG_CRC_WARN_USE,
        PNG_CRC_QUIET_USE, PNG_CRC_ERROR_QUIT };
    /* By the critical setting, and by the ancillary setting. */
    static const char by_crit[3] = { 'e', 'w', 'u' };
    static const char by_ancil[4] = { 'w', 'w', 'u', 'e' };
    static const struct { int color_type; const char *name; int rule; } cases[6] = {
        { PNG_COLOR_TYPE_RGB, "tEXt", ANCILLARY },
        { PNG_COLOR_TYPE_PALETTE, "IHDR", CRITICAL },
        { PNG_COLOR_TYPE_PALETTE, "IDAT", CRITICAL },
        { PNG_COLOR_TYPE_PALETTE, "PLTE", CRITICAL },
        { PNG_COLOR_TYPE_RGB, "PLTE", AS_ANCILLARY },
        { PNG_COLOR_TYPE_RGB, "IEND", AS_ANCILLARY },
    };
    int k, c, a, ok = 1, wrote = 1;
    png_bytep ihdr, text;
    char line[96];

    /* The writer: the CRC is 0 where the setting ignores it. */
    wrote = write_crc_image(PNG_COLOR_TYPE_RGB, PNG_CRC_QUIET_USE, PNG_CRC_NO_CHANGE);
    ihdr = find_crc("IHDR");
    text = find_crc("tEXt");
    CHECK("a writer ignoring critical CRCs writes 0 for IHDR only", wrote &&
        ihdr != NULL && png_get_uint_32(ihdr) == 0 && text != NULL && png_get_uint_32(text) != 0);
    wrote = write_crc_image(PNG_COLOR_TYPE_RGB, PNG_CRC_NO_CHANGE, PNG_CRC_QUIET_USE);
    ihdr = find_crc("IHDR");
    text = find_crc("tEXt");
    CHECK("a writer ignoring ancillary CRCs writes 0 for tEXt only", wrote &&
        ihdr != NULL && png_get_uint_32(ihdr) != 0 && text != NULL && png_get_uint_32(text) == 0);

    wrote = 1;
    for (k = 0; k < 6; k++) {
        for (c = 0; c < 3; c++) {
            for (a = 0; a < 4; a++) {
                int ancillary_rules = cases[k].rule == ANCILLARY ||
                    (cases[k].rule == AS_ANCILLARY && c != 2);
                char want = ancillary_rules ? by_ancil[a] : by_crit[c];
                char got;
                if (!write_crc_image(cases[k].color_type, PNG_CRC_DEFAULT, PNG_CRC_DEFAULT) ||
                    !break_crc(cases[k].name)) {
                    wrote = 0;
                    continue;
                }
                got = read_crc_case(cases[k].name, crits[c], ancils[a]);
                if (got != want) {
                    snprintf(line, sizeof line, "%s in colour type %d, actions (%d, %d): %c, want %c",
                        cases[k].name, cases[k].color_type, crits[c], ancils[a], got, want);
                    printf("  %s\n", line);
                    ok = 0;
                }
            }
        }
    }
    CHECK("the bad-CRC streams are written", wrote);
    CHECK("a bad CRC follows the crc actions in every setting", wrote && ok);
}

/* The read callback changes the CRC action while the stored CRC is read.
 * Upstream decides whether to compare before that read (png_crc_error) and
 * chooses warning or error after it (png_crc_finish_critical), so the
 * compare follows the action before the switch and the message the action
 * after it. */
static char read_switching_case(int color_type, const char *name, int crit, int ancil,
    int to_crit, int to_ancil)
{
    png_bytep crc;
    char got;

    if (!write_crc_image(color_type, PNG_CRC_DEFAULT, PNG_CRC_DEFAULT) || !break_crc(name) ||
        (crc = find_crc(name)) == NULL)
        return '!';
    switch_at = (size_t)(crc - stream);
    switch_crit = to_crit;
    switch_ancil = to_ancil;
    got = read_crc_case(name, crit, ancil);
    switch_at = (size_t)-1;
    return switched == 1 ? got : '!';
}

static void check_crc_switch_in_callback(void)
{
    char plte = read_switching_case(PNG_COLOR_TYPE_PALETTE, "PLTE",
        PNG_CRC_ERROR_QUIT, PNG_CRC_DEFAULT, PNG_CRC_QUIET_USE, PNG_CRC_NO_CHANGE);
    char text = read_switching_case(PNG_COLOR_TYPE_RGB, "tEXt",
        PNG_CRC_DEFAULT, PNG_CRC_ERROR_QUIT, PNG_CRC_NO_CHANGE, PNG_CRC_QUIET_USE);

    printf("  crc switched in the callback: PLTE %c, tEXt %c\n", plte, text);
    /* Compared under ERROR_QUIT; QUIET_USE sets CRITICAL_USE: a warning. */
    CHECK("a critical CRC is compared by the action before the callback switches it",
        plte == 'w');
    /* Compared under ERROR_QUIT; QUIET_USE keeps ANCILLARY_NOWARN: an error. */
    CHECK("an ancillary CRC is compared by the action before the callback switches it",
        text == 'e');
}

/* Getters hand out pointers into the info's own blocks; a setter given one
 * back must finish reading it before it frees or replaces the block (#84,
 * CVE-2026-34757). The setters of the palette-sized blocks (hIST, tRNS) and
 * of the fixed fields and strings (bKGD, sBIT, tIME, sCAL) each get the
 * getter's pointer. */
static void check_getter_setter_aliasing(void)
{
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    png_infop i = png_create_info_struct(p);
    png_color pal[3] = { { 1, 2, 3 }, { 4, 5, 6 }, { 7, 8, 9 } };
    png_uint_16 hist[3] = { 10, 20, 30 }, *gh = NULL;
    png_byte alpha[3] = { 0, 128, 7 }, *ga = NULL;
    png_color_16 key = { 0, 1, 2, 3, 0 }, *gk = NULL, bg = { 4, 5, 6, 7, 8 }, *gb = NULL;
    png_color_8 sb = { 1, 2, 3, 4, 5 }, *gs = NULL;
    png_time t = { 2026, 12, 3, 4, 5, 6 }, *gt = NULL;
    int nt = -1;
    int unit = -1;
    png_charp gw = NULL, gh2 = NULL;

    set_ihdr(p, i, 4, 4, 8, PNG_COLOR_TYPE_PALETTE, 0, 0, 0);
    png_set_PLTE(p, i, pal, 3);
    png_set_hIST(p, i, hist);
    CHECK("hIST getter returns the info's block", png_get_hIST(p, i, &gh) == PNG_INFO_hIST &&
        gh != NULL && gh != hist);
    png_set_hIST(p, i, gh);
    CHECK("hIST getter to setter aliasing", png_get_hIST(p, i, &gh) == PNG_INFO_hIST &&
        gh[0] == 10 && gh[1] == 20 && gh[2] == 30);

    png_set_tRNS(p, i, alpha, 3, NULL);
    CHECK("tRNS getter returns the info's block", png_get_tRNS(p, i, &ga, &nt, &gk) == PNG_INFO_tRNS &&
        ga != NULL && ga != alpha && nt == 3);
    png_set_tRNS(p, i, ga, nt, gk);
    CHECK("tRNS alpha getter to setter aliasing", png_get_tRNS(p, i, &ga, &nt, &gk) == PNG_INFO_tRNS &&
        nt == 3 && ga[0] == 0 && ga[1] == 128 && ga[2] == 7 && ga[3] == 255);
    png_set_tRNS(p, i, ga, 2, NULL);
    CHECK("tRNS alpha getter to setter aliasing with fewer entries", png_get_tRNS(p, i, &ga, &nt, &gk) ==
        PNG_INFO_tRNS && nt == 2 && ga[0] == 0 && ga[1] == 128);
    png_destroy_read_struct(&p, &i, NULL);

    p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, record_warning);
    i = png_create_info_struct(p);
    set_ihdr(p, i, 4, 4, 8, PNG_COLOR_TYPE_RGB, 0, 0, 0);
    png_set_tRNS(p, i, NULL, 0, &key);
    CHECK("tRNS getter returns the info's colour key", png_get_tRNS(p, i, &ga, &nt, &gk) == PNG_INFO_tRNS &&
        gk != NULL && gk != &key && ga == NULL);
    png_set_tRNS(p, i, ga, nt, gk);
    CHECK("tRNS colour key getter to setter aliasing", png_get_tRNS(p, i, &ga, &nt, &gk) == PNG_INFO_tRNS &&
        gk != NULL && gk->red == 1 && gk->green == 2 && gk->blue == 3);

    png_set_bKGD(p, i, &bg);
    CHECK("bKGD getter returns the info's field", png_get_bKGD(p, i, &gb) == PNG_INFO_bKGD && gb != &bg);
    png_set_bKGD(p, i, gb);
    CHECK("bKGD getter to setter aliasing", png_get_bKGD(p, i, &gb) == PNG_INFO_bKGD &&
        gb->index == 4 && gb->red == 5 && gb->green == 6 && gb->blue == 7 && gb->gray == 8);

    png_set_sBIT(p, i, &sb);
    CHECK("sBIT getter returns the info's field", png_get_sBIT(p, i, &gs) == PNG_INFO_sBIT && gs != &sb);
    png_set_sBIT(p, i, gs);
    CHECK("sBIT getter to setter aliasing", png_get_sBIT(p, i, &gs) == PNG_INFO_sBIT &&
        gs->red == 1 && gs->green == 2 && gs->blue == 3 && gs->gray == 4 && gs->alpha == 5);

    png_set_tIME(p, i, &t);
    CHECK("tIME getter returns the info's field", png_get_tIME(p, i, &gt) == PNG_INFO_tIME && gt != &t);
    png_set_tIME(p, i, gt);
    CHECK("tIME getter to setter aliasing", png_get_tIME(p, i, &gt) == PNG_INFO_tIME &&
        gt->year == 2026 && gt->month == 12 && gt->day == 3 && gt->hour == 4 && gt->minute == 5 &&
        gt->second == 6);

    png_set_sCAL_s(p, i, PNG_SCALE_METER, "1.5", "22.25");
    CHECK("sCAL_s getter returns the info's strings", png_get_sCAL_s(p, i, &unit, &gw, &gh2) == PNG_INFO_sCAL &&
        unit == PNG_SCALE_METER && strcmp(gw, "1.5") == 0 && strcmp(gh2, "22.25") == 0);
    png_set_sCAL_s(p, i, unit, gw, gh2);
    CHECK("sCAL_s getter to setter aliasing", png_get_sCAL_s(p, i, &unit, &gw, &gh2) == PNG_INFO_sCAL &&
        unit == PNG_SCALE_METER && strcmp(gw, "1.5") == 0 && strcmp(gh2, "22.25") == 0);
    png_destroy_read_struct(&p, &i, NULL);
}

/* Lifetimes of zlib's input (#84, CVE-2026-46675). A chunk whose zlib stream
 * is read with the input pointing into the handler's stack frame, or into the
 * buffer that holds the chunk, can leave that pointer behind: the handler
 * returns (the error is a warning) or the application's error or warning
 * function jumps out of it. png_read_end called before any row is read then
 * finishes the image data on that same stream. Each case builds the file in
 * memory, runs png_read_info (and jumps out of it), overwrites the stack the
 * handler used, calls png_read_end, and records how it ended. The allocator
 * the application gives overwrites each block it frees with the same fill.
 * Run once for each of two fills, one outcome comes out unless something read
 * memory that was given back. */
static unsigned long lt_crc(const unsigned char *b, size_t n)
{
    unsigned long c = 0xffffffffUL;
    size_t i;
    int k;

    for (i = 0; i < n; i++) {
        c ^= b[i];
        for (k = 0; k < 8; k++)
            c = (c & 1) ? 0xedb88320UL ^ (c >> 1) : c >> 1;
    }
    return c ^ 0xffffffffUL;
}

static size_t lt_chunk(unsigned char *out, const char *name, const unsigned char *data, size_t n)
{
    unsigned long c;

    png_save_uint_32(out, (png_uint_32)n);
    memcpy(out + 4, name, 4);
    if (n)
        memcpy(out + 8, data, n);
    c = lt_crc(out + 4, 4 + n);
    png_save_uint_32(out + 8 + n, (png_uint_32)c);
    return 12 + n;
}

/* A zlib stream of one stored block that declares `declared` bytes and holds
 * `have` of them (all zero but the first four, which say `first`), then the
 * Adler-32 when `trailer` is set. With have < declared the stream is cut
 * short. */
static size_t lt_zstored(unsigned char *out, size_t declared, size_t have, png_uint_32 first, int trailer)
{
    size_t n = 0, k;
    unsigned long a = 1, b = 0;

    out[n++] = 0x78;
    out[n++] = 0x01;
    out[n++] = 1;
    out[n++] = (unsigned char)declared;
    out[n++] = (unsigned char)(declared >> 8);
    out[n++] = (unsigned char)~declared;
    out[n++] = (unsigned char)(~declared >> 8);
    for (k = 0; k < have; k++) {
        unsigned char c = k < 4 ? (unsigned char)(first >> (24 - 8 * k)) : 0;

        out[n++] = c;
        a = (a + c) % 65521UL;
        b = (b + a) % 65521UL;
    }
    if (trailer) {
        png_save_uint_32(out + n, (png_uint_32)((b << 16) | a));
        n += 4;
    }
    return n;
}

/* A complete stream of two blocks: a stored block of `declared` bytes (the
 * first four say `first`), then a final block of fixed Huffman codes for
 * nine zero bytes. Zlib parses the second block's header as soon as the
 * first block's bytes are out, so the input it still holds after the first
 * `declared` output bytes is that block's literals, its end code and the
 * Adler-32: 12 bytes, which decode differently from different fills. */
static size_t lt_zstored_huff(unsigned char *out, size_t declared, png_uint_32 first)
{
    size_t n = lt_zstored(out, declared, declared, first, 0), k;
    unsigned long a = 1, b = 0, bits = 0;
    int nbits = 0, i;

    out[2] = 0;
    for (k = 0; k < declared + 9; k++) {
        unsigned char c = k < 4 ? (unsigned char)(first >> (24 - 8 * k)) : 0;

        a = (a + (k < declared ? c : 0)) % 65521UL;
        b = (b + a) % 65521UL;
    }
    /* BFINAL, then BTYPE 01 (least significant bit first). */
#define LT_BITS(v, count) do { \
        bits |= (unsigned long)(v) << nbits; \
        nbits += (count); \
        while (nbits >= 8) { out[n++] = (unsigned char)bits; bits >>= 8; nbits -= 8; } \
    } while (0)
    LT_BITS(1, 1);
    LT_BITS(1, 2);
    /* Nine literals of 0: the code 00110000, most significant bit first. */
    for (k = 0; k < 9; k++)
        for (i = 7; i >= 0; i--)
            LT_BITS((0x30 >> i) & 1, 1);
    /* The end of block, seven zero bits. */
    LT_BITS(0, 7);
#undef LT_BITS
    if (nbits > 0)
        out[n++] = (unsigned char)bits;
    png_save_uint_32(out + n, (png_uint_32)((b << 16) | a));
    return n + 4;
}

enum {
    LT_ICCP_BAD_HEADER, LT_ICCP_BAD_HEADER_HUFF, LT_ICCP_CUT, LT_ZTXT_CUT, LT_ZTXT_NO_TRAILER,
    LT_ZTXT_WHOLE, LT_KINDS
};

static const char *const lt_names[LT_KINDS] = {
    "iCCP with a bad header", "iCCP with a bad header and a second block", "iCCP cut short",
    "zTXt cut short", "zTXt without its trailer", "zTXt"
};

static unsigned char lt_png[1024];
static size_t lt_len, lt_pos;

static void lt_build(int kind)
{
    static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
    static const unsigned char gray[13] = { 0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0 };
    static const unsigned char idat[10] = { 0x78, 0x9c, 0x63, 0x60, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01 };
    unsigned char data[300];
    size_t n;

    /* The keyword "k", its NUL and the compression method 0. */
    memcpy(data, "k\0\0", 3);
    n = 3;
    switch (kind) {
    case LT_ICCP_BAD_HEADER:
        /* A profile of 132 bytes with no signature: a complaint. */
        n += lt_zstored(data + n, 132, 132, 132, 1);
        break;
    case LT_ICCP_BAD_HEADER_HUFF:
        n += lt_zstored_huff(data + n, 132, 132);
        break;
    case LT_ICCP_CUT:
        n += lt_zstored(data + n, 200, 100, 200, 0);
        break;
    case LT_ZTXT_CUT:
        n += lt_zstored(data + n, 50, 20, 0, 0);
        break;
    case LT_ZTXT_WHOLE:
        n += lt_zstored(data + n, 50, 50, 0, 1);
        break;
    default:
        n += lt_zstored(data + n, 50, 50, 0, 0);
        break;
    }
    memcpy(lt_png, sig, 8);
    lt_len = 8;
    lt_len += lt_chunk(lt_png + lt_len, "IHDR", gray, 13);
    lt_len += lt_chunk(lt_png + lt_len, kind <= LT_ICCP_CUT ? "iCCP" : "zTXt", data, n);
    lt_len += lt_chunk(lt_png + lt_len, "IDAT", idat, sizeof idat);
    lt_len += lt_chunk(lt_png + lt_len, "IEND", NULL, 0);
    lt_pos = 0;
}

static void lt_read(png_structp png_ptr, png_bytep data, size_t length)
{
    if (lt_pos + length > lt_len)
        png_error(png_ptr, "short read");
    memcpy(data, lt_png + lt_pos, length);
    lt_pos += length;
}

/* Overwrite the stack below the caller, where the frames of the handler that
 * jumped out lay. Not inlined: a frame of the caller would lie above them. */
__attribute__((noinline)) static void lt_scribble(int fill)
{
    volatile unsigned char pad[16384];
    size_t k;

    for (k = 0; k < sizeof pad; k++)
        pad[k] = (unsigned char)fill;
}

/* The application's allocator: it refuses its `lt_fail_at`th block (0: none)
 * and overwrites each block it frees with `lt_poison`. */
static unsigned lt_calls, lt_fail_at;
static int lt_poison;

static png_voidp lt_malloc(png_structp png_ptr, size_t size)
{
    size_t *block;

    (void)png_ptr;
    if (++lt_calls == lt_fail_at)
        return NULL;
    block = malloc(size + 16);
    if (block == NULL)
        return NULL;
    block[0] = size;
    return (png_bytep)block + 16;
}

static void lt_free(png_structp png_ptr, png_voidp ptr)
{
    size_t *block;

    (void)png_ptr;
    if (ptr == NULL)
        return;
    block = (size_t *)((png_bytep)ptr - 16);
    memset(ptr, lt_poison, block[0]);
    free(block);
}

/* A warning function that jumps out of the library. */
static void jumping_warning(png_structp png_ptr, png_const_charp msg)
{
    (void)png_ptr;
    snprintf(last_warning, sizeof last_warning, "%s", msg);
    warning_count++;
    if (jump_armed) {
        jump_armed = 0;
        longjmp(app_jmp, 8);
    }
}

struct lt_outcome {
    int info_rc;        /* png_read_info: 0, or the jump value */
    char info_error[256];
    int end_rc;         /* png_read_end after it */
    char end_error[256];
    char end_warning[256];
    int end_warnings;
    int refused;        /* the allocator refused the block asked for */
};

/* png_read_info, png_read_end, and the struct's destruction, with benign
 * errors `benign`, the warning function jumping out when `warn_jumps`, and
 * the allocator's `fail_at`th block refused. */
static void lt_run(int kind, int benign, int warn_jumps, unsigned fail_at, int fill, struct lt_outcome *o)
{
    png_structp r = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, NULL, jumping_error,
        warn_jumps ? jumping_warning : record_warning, NULL, lt_malloc, lt_free);
    png_infop ri = png_create_info_struct(r);

    memset(o, 0, sizeof *o);
    lt_build(kind);
    lt_poison = fill;
    png_set_read_fn(r, NULL, lt_read);
    png_set_benign_errors(r, benign);
    reset_warnings();
    last_error[0] = 0;
    lt_calls = 0;
    lt_fail_at = fail_at;
    TRY(o->info_rc, png_read_info(r, ri));
    o->refused = fail_at != 0 && lt_calls >= fail_at;
    lt_fail_at = 0;
    snprintf(o->info_error, sizeof o->info_error, "%s", last_error);
    lt_scribble(fill);
    reset_warnings();
    last_error[0] = 0;
    TRY(o->end_rc, png_read_end(r, ri));
    snprintf(o->end_error, sizeof o->end_error, "%s", last_error);
    snprintf(o->end_warning, sizeof o->end_warning, "%s", last_warning);
    o->end_warnings = warning_count;
    png_destroy_read_struct(&r, &ri, NULL);
}

static int lt_same_end(const struct lt_outcome *a, const struct lt_outcome *b)
{
    return a->end_rc == b->end_rc && a->end_warnings == b->end_warnings &&
        strcmp(a->end_error, b->end_error) == 0 && strcmp(a->end_warning, b->end_warning) == 0;
}

static void lt_show(const char *what, const struct lt_outcome *a, const struct lt_outcome *b)
{
    if (getenv("LT_VERBOSE"))
        printf("INFO: %s: info rc %d \"%s\"; end, fill 00: rc %d \"%s\" w%d \"%s\"; fill ff: rc %d \"%s\" w%d \"%s\"\n",
            what, a->info_rc, a->info_error, a->end_rc, a->end_error, a->end_warnings,
            a->end_warning, b->end_rc, b->end_error, b->end_warnings, b->end_warning);
}

/* A check whose outcome, in upstream's library, depends on the contents of a stack frame (ABI-021): asserted for this library, printed for the reference, which a rebuild or a compiler change can move without any change here. */
static void lt_frame_check(const char *name, int same)
{
#ifdef SMOKE_REFERENCE
    printf("INFO: %s: %s under both fills (not asserted for the reference library)\n", name,
        same ? "same" : "differs");
#else
    CHECK(name, same);
#endif
}

/* The kinds whose complaint is raised while the handler's stream is still attached: pngrutil.c of 1.6.59 raises the complaints about the header (png_icc_check_header, 1407) between the claim at 1383 and the detach at 1529, with zlib's input pointing at the handler's own arrays (1389, 581). The other kinds raise after a detach: the truncated profile's message at 1550, the zTXt flows' at 2562 after png_decompress_chunk's detach at 818. A jump there leaves no input behind in upstream either, so their outcome cannot depend on the frame. */
static int lt_raises_attached(int kind)
{
    return kind == LT_ICCP_BAD_HEADER || kind == LT_ICCP_BAD_HEADER_HUFF;
}

static void check_zlib_input_lifetime(void)
{
    int kind, benign;
    char name[200];

    /* The error left as it is raised (benign errors off, the default of the
     * checks above), or a warning (on). */
    for (kind = 0; kind < LT_KINDS; kind++) {
        for (benign = 0; benign <= 1; benign++) {
            struct lt_outcome a, b;

            lt_run(kind, benign, 0, 0, 0x00, &a);
            lt_run(kind, benign, 0, 0, 0xff, &b);
            snprintf(name, sizeof name, "%s, benign errors %d", lt_names[kind], benign);
            lt_show(name, &a, &b);
            snprintf(name, sizeof name,
                "%s, benign errors %d: png_read_end before any row does not read what the chunk left",
                lt_names[kind], benign);
            /* With benign errors on and a warning function that returns, the
             * handler comes back through its detach: only the error that
             * jumps leaves the stream attached. */
            if (lt_raises_attached(kind) && benign == 0)
                lt_frame_check(name, lt_same_end(&a, &b));
            else
                CHECK(name, lt_same_end(&a, &b));
        }
    }

    /* The cases above prove nothing unless the handler raised in the middle
     * of its stream, where the stack held the rest of it. */
    {
        struct lt_outcome a;

        lt_run(LT_ICCP_BAD_HEADER_HUFF, 0, 0, 0, 0x00, &a);
        CHECK("the iCCP with a bad header raises in the middle of its stream",
            a.info_rc == 7 && strstr(a.info_error, "iCCP: profile 'k'") != NULL);
    }

    /* The warning function jumping out of the library, with no block refused
     * (the complaint about the profile is a warning with benign errors on) and
     * then with each block of the read refused in turn: zlib's refusals are
     * raised as warnings once zlib has returned. */
    for (kind = 0; kind < LT_KINDS; kind++) {
        unsigned at, runs = 0, differ = 0;

        for (at = 0; at <= 60; at++) {
            struct lt_outcome a, b;

            lt_run(kind, 1, 1, at, 0x00, &a);
            if (at > 0 && !a.refused)
                break;
            lt_run(kind, 1, 1, at, 0xff, &b);
            runs++;
            if (!lt_same_end(&a, &b)) {
                differ++;
                snprintf(name, sizeof name, "%s, block %u refused", lt_names[kind], at);
                lt_show(name, &a, &b);
            }
        }
        if (getenv("LT_VERBOSE"))
            printf("INFO: %s: %u runs\n", lt_names[kind], runs);
        snprintf(name, sizeof name,
            "%s, a warning that jumps out, with no block and with each block refused: png_read_end does not read what the chunk left",
            lt_names[kind]);
        CHECK("the sweep ran more than one read", runs > 1);
        if (lt_raises_attached(kind))
            lt_frame_check(name, differ == 0);
        else
            CHECK(name, differ == 0);
    }
}

/* The decoder and the info own different blocks (#84, CVE-2026-33416): an
 * image with a palette and a tRNS is read through png_set_expand, with the
 * info's palette and tRNS freed (png_free_data), or the whole info destroyed,
 * after png_read_info and after png_read_update_info. The allocator
 * overwrites what it frees, so rows made from a block the info gave back
 * differ from the rows of a read that frees nothing. */
static const png_byte lt_pal_idx[2][4] = { { 0, 1, 2, 0 }, { 2, 1, 0, 1 } };
static const png_byte lt_pal_rgb[3][3] = { { 10, 20, 30 }, { 40, 50, 60 }, { 70, 80, 90 } };
static const png_byte lt_pal_alpha[3] = { 0, 128, 200 };

/* A zlib stream of one final stored block holding `data`. */
static size_t lt_zraw(unsigned char *out, const unsigned char *data, size_t n)
{
    size_t at = 0, k;
    unsigned long a = 1, b = 0;

    out[at++] = 0x78;
    out[at++] = 0x01;
    out[at++] = 1;
    out[at++] = (unsigned char)n;
    out[at++] = (unsigned char)(n >> 8);
    out[at++] = (unsigned char)~n;
    out[at++] = (unsigned char)(~n >> 8);
    for (k = 0; k < n; k++) {
        out[at++] = data[k];
        a = (a + data[k]) % 65521UL;
        b = (b + a) % 65521UL;
    }
    png_save_uint_32(out + at, (png_uint_32)((b << 16) | a));
    return at + 4;
}

static void lt_build_palette(void)
{
    static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
    static const unsigned char ihdr[13] = { 0, 0, 0, 4, 0, 0, 0, 2, 8, 3, 0, 0, 0 };
    unsigned char raw[10], z[64];
    size_t zn;
    int y, x;

    for (y = 0; y < 2; y++) {
        raw[5 * y] = 0;
        for (x = 0; x < 4; x++)
            raw[5 * y + 1 + x] = lt_pal_idx[y][x];
    }
    zn = lt_zraw(z, raw, sizeof raw);
    memcpy(lt_png, sig, 8);
    lt_len = 8;
    lt_len += lt_chunk(lt_png + lt_len, "IHDR", ihdr, 13);
    lt_len += lt_chunk(lt_png + lt_len, "PLTE", &lt_pal_rgb[0][0], 9);
    lt_len += lt_chunk(lt_png + lt_len, "tRNS", lt_pal_alpha, 3);
    lt_len += lt_chunk(lt_png + lt_len, "IDAT", z, zn);
    lt_len += lt_chunk(lt_png + lt_len, "IEND", NULL, 0);
    lt_pos = 0;
}

/* How the info gives its blocks back, and when. */
enum { LT_KEEP, LT_FREE_AFTER_INFO, LT_FREE_AFTER_UPDATE, LT_DESTROY_AFTER_INFO, LT_DESTROY_AFTER_UPDATE, LT_RELEASES };

static const char *const lt_release_names[LT_RELEASES] = {
    "nothing freed", "palette and tRNS freed after png_read_info", "palette and tRNS freed after png_read_update_info",
    "info destroyed after png_read_info, with no png_read_update_info", "info destroyed after png_read_update_info"
};

/* Read the palette image, and store its two rows of RGBA in `rows`; 0 when
 * the read jumped out. */
static int lt_decode_palette(int release, int fill, png_byte rows[2][16])
{
    png_structp r = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, NULL, jumping_error,
        record_warning, NULL, lt_malloc, lt_free);
    png_infop ri = png_create_info_struct(r);
    png_bytep ptrs[2] = { rows[0], rows[1] };
    int rc;

    lt_build_palette();
    lt_poison = fill;
    lt_fail_at = 0;
    memset(rows, 0, 32);
    png_set_read_fn(r, NULL, lt_read);
    TRY(rc, {
        png_read_info(r, ri);
        if (release == LT_FREE_AFTER_INFO)
            png_free_data(r, ri, PNG_FREE_PLTE | PNG_FREE_TRNS, -1);
        else if (release == LT_DESTROY_AFTER_INFO)
            png_destroy_info_struct(r, &ri);
        png_set_expand(r);
        /* png_read_update_info takes the info, which upstream dereferences:
         * with it gone the rows start on their first read. */
        if (release != LT_DESTROY_AFTER_INFO)
            png_read_update_info(r, ri);
        if (release == LT_FREE_AFTER_UPDATE)
            png_free_data(r, ri, PNG_FREE_PLTE | PNG_FREE_TRNS, -1);
        else if (release == LT_DESTROY_AFTER_UPDATE)
            png_destroy_info_struct(r, &ri);
        png_read_image(r, ptrs);
        png_read_end(r, NULL);
    });
    png_destroy_read_struct(&r, &ri, NULL);
    return rc == 0;
}

static void check_info_decoder_separate(void)
{
    png_byte control[2][16], rows[2][16];
    int y, x, expected = 1, release, fill;
    char name[160];

    CHECK("the palette image is read with nothing freed", lt_decode_palette(LT_KEEP, 0x00, control));
    for (y = 0; y < 2; y++)
        for (x = 0; x < 4; x++) {
            const png_byte *rgb = lt_pal_rgb[lt_pal_idx[y][x]];

            expected &= control[y][4 * x] == rgb[0] && control[y][4 * x + 1] == rgb[1] &&
                control[y][4 * x + 2] == rgb[2] && control[y][4 * x + 3] == lt_pal_alpha[lt_pal_idx[y][x]];
        }
    CHECK("png_set_expand turns the palette and tRNS into RGBA", expected);
    for (release = LT_FREE_AFTER_INFO; release < LT_RELEASES; release++) {
        int same = 1;

        for (fill = 0; fill < 2; fill++)
            same &= lt_decode_palette(release, fill ? 0xa5 : 0x00, rows) && memcmp(rows, control, 32) == 0;
        snprintf(name, sizeof name, "the rows are the same with the %s", lt_release_names[release]);
        CHECK(name, same);
    }
}

/* CVE-2019-7317: png_image_finish_read frees the image inside the call that
 * runs it under setjmp when the read fails, and the application's own
 * png_image_free then runs on the image, twice. The failure here comes in
 * the middle of the decoding, from image data that ends before the image
 * does. The sanitizer build holds the frees to one. */
static void check_png_image_free_after_failed_read(void)
{
    static const unsigned char sig[8] = { 137, 80, 78, 71, 13, 10, 26, 10 };
    static const unsigned char ihdr[13] = { 0, 0, 0, 2, 0, 0, 0, 2, 8, 2, 0, 0, 0 };
    unsigned char z[64], file[256], out[2 * 2 * 4];
    size_t zn = lt_zstored(z, 14, 6, 0, 0), n = 8;
    png_image image;
    int begun, finished;

    memcpy(file, sig, 8);
    n += lt_chunk(file + n, "IHDR", ihdr, 13);
    n += lt_chunk(file + n, "IDAT", z, zn);
    n += lt_chunk(file + n, "IEND", NULL, 0);

    memset(&image, 0, sizeof image);
    image.version = PNG_IMAGE_VERSION;
    begun = png_image_begin_read_from_memory(&image, file, n);
    CHECK("an image whose data ends early begins to read", begun && image.width == 2 && image.height == 2);
    image.format = PNG_FORMAT_RGBA;
    finished = png_image_finish_read(&image, NULL, out, 0, NULL);
    CHECK("png_image_finish_read fails on it, and frees the image", finished == 0 &&
        PNG_IMAGE_FAILED(image) && image.opaque == NULL);
    png_image_free(&image);
    png_image_free(&image);
    CHECK("png_image_free after the failed read, twice", image.opaque == NULL);
    png_image_free(NULL);
}

/* Write a 1x1 gray image holding one text entry whose key is `key` (compression
 * `compression`) into `stream`, up to and including png_write_info. The return
 * is 0, or the jump value of an error; the warnings are in first_warning and
 * warning_count. */
static int write_info_with_key(const char *key, int compression)
{
    png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_infop wi = png_create_info_struct(w);
    png_text text;
    char value[] = "v";
    int rc;

    memset(&text, 0, sizeof text);
    text.compression = compression;
    text.key = (char *)key;
    text.text = value;
    stream_len = stream_pos = 0;
    reset_warnings();
    last_error[0] = 0;
    png_set_write_fn(w, NULL, buf_write, buf_flush);
    png_set_IHDR(w, wi, 1, 1, 8, PNG_COLOR_TYPE_GRAY, PNG_INTERLACE_NONE,
        PNG_COMPRESSION_TYPE_BASE, PNG_FILTER_TYPE_BASE);
    png_set_text(w, wi, &text, 1);
    TRY(rc, png_write_info(w, wi));
    png_destroy_write_struct(&w, &wi);
    return rc;
}

/* The data of the first chunk `name` in `stream` and its length, or NULL. */
static png_bytep find_chunk(const char *name, png_uint_32 *length)
{
    size_t at = 8;

    while (at + 12 <= stream_len) {
        png_uint_32 len = png_get_uint_32(stream + at);
        if (at + 12 + len > stream_len)
            return NULL;
        if (memcmp(stream + at + 4, name, 4) == 0) {
            *length = len;
            return stream + at + 8;
        }
        at += 12 + len;
    }
    return NULL;
}

/* png_check_keyword (pngset.c) as png_write_info reaches it: a keyword that
 * cleans to nothing raises "<chunk>: invalid keyword" with no warning, one of
 * 80 bytes is cut to 79 with the warning "keyword truncated". */
static void check_write_keywords(void)
{
    static const struct { int compression; const char *chunk; const char *error; } kinds[3] = {
        { PNG_TEXT_COMPRESSION_NONE, "tEXt", "tEXt: invalid keyword" },
        { PNG_TEXT_COMPRESSION_zTXt, "zTXt", "zTXt: invalid keyword" },
        { PNG_ITXT_COMPRESSION_NONE, "iTXt", "iTXt: invalid keyword" },
    };
    char k79[80], k80[81];
    png_bytep data;
    png_uint_32 len = 0;
    int k, rc;

    for (k = 0; k < 3; k++) {
        char name[96];
        rc = write_info_with_key(" ", kinds[k].compression);
        snprintf(name, sizeof name, "a one-space keyword is refused by %s, with no warning", kinds[k].chunk);
        CHECK(name, rc == 7 && strcmp(last_error, kinds[k].error) == 0 &&
            warning_count == 0 && find_chunk(kinds[k].chunk, &len) == NULL);
    }

    memset(k79, 'k', 79);
    k79[79] = 0;
    memset(k80, 'k', 80);
    k80[80] = 0;

    rc = write_info_with_key(k79, PNG_TEXT_COMPRESSION_NONE);
    data = find_chunk("tEXt", &len);
    CHECK("a 79-byte keyword is written whole, with no warning", rc == 0 && warning_count == 0 &&
        data != NULL && len == 79 + 1 + 1 && memcmp(data, k79, 80) == 0 && data[80] == 'v');

    rc = write_info_with_key(k80, PNG_TEXT_COMPRESSION_NONE);
    data = find_chunk("tEXt", &len);
    CHECK("an 80-byte keyword is cut to 79 bytes with one \"keyword truncated\" warning", rc == 0 &&
        warning_count == 1 && strcmp(first_warning, "keyword truncated") == 0 &&
        data != NULL && len == 79 + 1 + 1 && memcmp(data, k79, 80) == 0 && data[80] == 'v');
}

/* Run body(which) in a child with its stderr in a pipe: the child's stderr text
 * goes to `err` (NUL-terminated, `errsz` bytes at most) and its wait status to
 * `status`. Returns 1 when all of that worked; otherwise it records a FAIL
 * that names `label` and the call that failed, closes what it opened, and
 * returns 0. */
static int child_stderr(const char *label, void (*body)(int), int which, int *status, char *err, size_t errsz)
{
    int fds[2];
    pid_t child, waited;
    ssize_t n = 0, got = 0;
    char name[160];

    fflush(stdout);
    if (pipe(fds) < 0) {
        snprintf(name, sizeof name, "%s: pipe failed (errno %d)", label, errno);
        CHECK(name, 0);
        return 0;
    }
    child = fork();
    if (child < 0) {
        snprintf(name, sizeof name, "%s: fork failed (errno %d)", label, errno);
        CHECK(name, 0);
        close(fds[0]);
        close(fds[1]);
        return 0;
    }
    if (child == 0) {
        close(fds[0]);
        if (dup2(fds[1], 2) < 0)
            _exit(3);
        body(which);
        _exit(0);
    }
    close(fds[1]);
    while ((size_t)got < errsz - 1) {
        n = read(fds[0], err + got, errsz - 1 - (size_t)got);
        if (n < 0 && errno == EINTR)
            continue;
        if (n <= 0)
            break;
        got += n;
    }
    err[got] = 0;
    close(fds[0]);
    if (n < 0) {
        snprintf(name, sizeof name, "%s: read of the child's stderr failed (errno %d)", label, errno);
        CHECK(name, 0);
    }
    do
        waited = waitpid(child, status, 0);
    while (waited < 0 && errno == EINTR);
    if (waited != child) {
        snprintf(name, sizeof name, "%s: waitpid failed (errno %d)", label, errno);
        CHECK(name, 0);
        return 0;
    }
    return n >= 0;
}

/* A NULL png_ptr into png_error and png_longjmp: no handler and no jmp_buf to
 * reach, so the library prints the message (png_error only) and aborts
 * (pngerror.c: png_default_error, then png_longjmp, then PNG_ABORT). The call
 * runs in a child so the abort shows as a signal; the child's stderr is read
 * through a pipe. */
static void null_png_ptr_body(int which)
{
    if (which == 0)
        png_error(NULL, "null png_ptr");
    else if (which == 1)
        png_error(NULL, NULL);
    else
        png_longjmp(NULL, 1);
    _exit(10);
}

static void null_png_ptr_child(int which)
{
    int status = 0;
    char err[128];
    char name[160];
    static const char *what[3] = { "png_error", "png_error of a NULL message", "png_longjmp" };
    static const char *printed[3] = { "the message", "\"undefined\"", "nothing" };
    static const char *want[3] = { "libpng error: null png_ptr\n", "libpng error: undefined\n", "" };

    snprintf(name, sizeof name, "%s with a NULL png_ptr", what[which]);
    if (!child_stderr(name, null_png_ptr_body, which, &status, err, sizeof err))
        return;
    if (!WIFSIGNALED(status))
        printf("  child %s, not killed by a signal\n", WIFEXITED(status) ? "exited" : "stopped");
    else if (WTERMSIG(status) != SIGABRT)
        printf("  child killed by signal %d, not SIGABRT\n", WTERMSIG(status));
    snprintf(name, sizeof name, "%s with a NULL png_ptr aborts", what[which]);
    CHECK(name, WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT);
    snprintf(name, sizeof name, "%s with a NULL png_ptr prints %s", what[which], printed[which]);
    CHECK(name, strcmp(err, want[which]) == 0);
}

static void check_null_png_ptr_error(void)
{
    null_png_ptr_child(0);
    null_png_ptr_child(1);
    null_png_ptr_child(2);
}

/* The default warning handler prints "libpng warning: " and the message as
 * fprintf's %s does, so a NULL message prints as "(null)" with glibc
 * (pngerror.c: png_default_warning), where the default error handler
 * substitutes "undefined". A chunk warning with a struct names the chunk
 * alone; with no struct it is png_warning. */
static void warning_body(int which)
{
    png_structp p = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);

    switch (which) {
    case 0: png_warning(NULL, NULL); break;
    case 1: png_warning(p, NULL); break;
    case 2: png_chunk_warning(NULL, NULL); break;
    case 3: png_set_benign_errors(p, 1); png_benign_error(p, NULL); break;
    case 4: png_chunk_warning(p, NULL); break;
    case 5: png_warning(NULL, "text"); break;
    }
    png_destroy_write_struct(&p, NULL);
}

static void check_default_warning_text(void)
{
    static const struct { const char *call; const char *want; } cases[6] = {
        { "png_warning(NULL, NULL)", "libpng warning: (null)\n" },
        { "png_warning(png_ptr, NULL)", "libpng warning: (null)\n" },
        { "png_chunk_warning(NULL, NULL)", "libpng warning: (null)\n" },
        { "png_benign_error(png_ptr, NULL) as a warning", "libpng warning: (null)\n" },
        { "png_chunk_warning(png_ptr, NULL)", "libpng warning: [00][00][00][00]\n" },
        { "png_warning(NULL, \"text\")", "libpng warning: text\n" },
    };
    int k;

    for (k = 0; k < 6; k++) {
        int status = 0;
        char err[128];
        char name[160];

        snprintf(name, sizeof name, "default warning handler, %s", cases[k].call);
        if (!child_stderr(name, warning_body, k, &status, err, sizeof err))
            continue;
        snprintf(name, sizeof name, "%s prints \"%.*s\" and returns", cases[k].call,
            (int)strlen(cases[k].want) - 1, cases[k].want);
        CHECK(name, WIFEXITED(status) && WEXITSTATUS(status) == 0 && strcmp(err, cases[k].want) == 0);
    }
}

/* The CRC-32 of a chunk's type and data, as the PNG format defines it. */
static png_uint_32 chunk_crc32(const png_byte *p, size_t n)
{
    png_uint_32 c = 0xffffffffU;
    size_t i;
    int k;

    for (i = 0; i < n; i++) {
        c ^= p[i];
        for (k = 0; k < 8; k++)
            c = (c >> 1) ^ (0xedb88320U & (0U - (c & 1U)));
    }
    return c ^ 0xffffffffU;
}

/* CVE-2011-3328: a divide by zero in png_handle_cHRM's colour correction.
 * This is a cHRM chunk of all zero values, read with png_set_rgb_to_gray,
 * which derives the gray coefficients from the chromaticities. The stream is an
 * RGB image written with sRGB's cHRM, whose 32 bytes of data are then zeroed
 * with the chunk's CRC made right again. The read completes and the image
 * comes out gray, for this library and for Wolfi's. */
static void check_zero_chrm_with_rgb_to_gray(void)
{
    png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_infop wi = png_create_info_struct(w);
    png_structp r;
    png_infop ri;
    png_byte row[3] = { 10, 20, 30 };
    png_byte gray[3] = { 0, 0, 0 };
    png_bytep crc;
    int rc, wrote;

    stream_len = stream_pos = 0;
    png_set_write_fn(w, NULL, buf_write, buf_flush);
    png_set_IHDR(w, wi, 1, 1, 8, PNG_COLOR_TYPE_RGB, PNG_INTERLACE_NONE,
        PNG_COMPRESSION_TYPE_BASE, PNG_FILTER_TYPE_BASE);
    png_set_cHRM_fixed(w, wi, 31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000);
    TRY(rc, (png_write_info(w, wi), png_write_row(w, row), png_write_end(w, wi)));
    png_destroy_write_struct(&w, &wi);
    crc = find_crc("cHRM");
    wrote = rc == 0 && stream_len <= sizeof stream && crc != NULL && png_get_uint_32(crc - 40) == 32;
    CHECK("an RGB stream with a cHRM chunk is written", wrote);
    if (!wrote)
        return;
    memset(crc - 32, 0, 32);
    png_save_uint_32(crc, chunk_crc32(crc - 36, 36));

    r = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    ri = png_create_info_struct(r);
    stream_pos = 0;
    reset_warnings();
    last_error[0] = 0;
    png_set_read_fn(r, NULL, buf_read);
    TRY(rc, (png_read_info(r, ri), png_set_rgb_to_gray(r, 1, -1.0, -1.0), png_read_update_info(r, ri),
        png_read_row(r, gray, NULL), png_read_end(r, ri)));
    CHECK("an all-zero cHRM read with png_set_rgb_to_gray does not fail", rc == 0);
    CHECK("the image reads as gray with the default coefficients",
        png_get_color_type(r, ri) == PNG_COLOR_TYPE_GRAY && gray[0] >= 15 && gray[0] <= 22);
    png_destroy_read_struct(&r, &ri, NULL);
}

/* CVE-2013-7353 and CVE-2013-7354: a setter asked to add INT_MAX entries to
 * a table that already holds one must refuse before it reads the caller's
 * array or allocates (upstream's png_realloc_array and png_set_text_2 test
 * the count against INT_MAX less the entries held). The caller's array is
 * one entry in a block of exactly that size, so a read past it is a fault
 * under ASan, and the table must come out unchanged. With none held, a count
 * of INT_MAX is not refused by that arithmetic, so no test makes one. */
static void check_set_counts_near_int_max(void)
{
    const int int_max = 2147483647;
    png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_infop i = png_create_info_struct(p);
    png_text *text = calloc(1, sizeof *text), *got_text = NULL;
    png_sPLT_entry *ents = calloc(1, sizeof *ents);
    png_sPLT_t *pal = calloc(1, sizeof *pal), *got_pal = NULL;
    png_unknown_chunk *unk = calloc(1, sizeof *unk), *got_unk = NULL;
    png_byte *data = malloc(3);
    int rc, n = -1;

    if (!text || !ents || !pal || !unk || !data) {
        CHECK("the count tests allocate their buffers", 0);
        return;
    }
    text->compression = PNG_TEXT_COMPRESSION_NONE;
    text->key = "Title";
    text->text = "hello";
    ents->red = 1;
    pal->name = "first";
    pal->depth = 8;
    pal->entries = ents;
    pal->nentries = 1;
    memcpy(data, "abc", 3);
    memcpy(unk->name, "vpAg", 5);
    unk->data = data;
    unk->size = 3;
    unk->location = PNG_AFTER_IDAT;

    png_set_text(p, i, text, 1);
    reset_warnings();
    TRY(rc, png_set_text(p, i, text, int_max));
    CHECK("png_set_text refuses INT_MAX more entries as an error", rc == 7 &&
        strcmp(last_error, "Insufficient memory to store text") == 0);
    CHECK("the refusal of text is reported before anything is read", warning_count == 1 &&
        strstr(first_warning, "too many text chunks") != NULL);
    CHECK("a refused text count leaves the table as it was", png_get_text(p, i, &got_text, &n) == 1 &&
        n == 1 && strcmp(got_text[0].key, "Title") == 0 && strcmp(got_text[0].text, "hello") == 0);
    png_set_text(p, i, text, 1);
    CHECK("the text table takes entries after a refusal", png_get_text(p, i, &got_text, &n) == 2 &&
        strcmp(got_text[1].key, "Title") == 0);

    png_set_sPLT(p, i, pal, 1);
    reset_warnings();
    TRY(rc, png_set_sPLT(p, i, pal, int_max));
    CHECK("png_set_sPLT refuses INT_MAX more palettes with a warning", rc == 0 && warning_count == 1 &&
        strstr(first_warning, "too many sPLT chunks") != NULL);
    CHECK("a refused sPLT count leaves the table as it was", png_get_sPLT(p, i, &got_pal) == 1 &&
        strcmp(got_pal[0].name, "first") == 0 && got_pal[0].nentries == 1 && got_pal[0].entries[0].red == 1);
    png_set_sPLT(p, i, pal, 1);
    CHECK("the sPLT table takes palettes after a refusal", png_get_sPLT(p, i, &got_pal) == 2);

    png_set_unknown_chunks(p, i, unk, 1);
    reset_warnings();
    TRY(rc, png_set_unknown_chunks(p, i, unk, int_max));
    CHECK("png_set_unknown_chunks refuses INT_MAX more chunks with a warning", rc == 0 &&
        warning_count == 1 && strstr(first_warning, "too many unknown chunks") != NULL);
    CHECK("a refused unknown-chunk count leaves the table as it was",
        png_get_unknown_chunks(p, i, &got_unk) == 1 && strcmp((char *)got_unk[0].name, "vpAg") == 0 &&
        got_unk[0].size == 3 && got_unk[0].data[2] == 'c');
    png_set_unknown_chunks(p, i, unk, 1);
    CHECK("the unknown-chunk table takes chunks after a refusal", png_get_unknown_chunks(p, i, &got_unk) == 2);

    png_destroy_read_struct(&p, &i, NULL);
    free(text);
    free(ents);
    free(pal);
    free(unk);
    free(data);
}

/* LIBPNG-1.6.47-WRITEICCP: png_set_iCCP stores any length, and
 * png_write_info writes the chunk only for a profile of at least 132 bytes
 * whose header states its length (png_write_iCCP in 1.6.59 tests the length
 * before it reads the header). Each profile is a block of exactly its
 * length, so a read past it is a fault under ASan. */
static unsigned char sink[1024];
static size_t sink_len;

static void sink_write(png_structp png_ptr, png_bytep data, size_t length)
{
    (void)png_ptr;
    if (length <= sizeof sink - sink_len)
        memcpy(sink + sink_len, data, length);
    sink_len += length;
}

static int sink_has_iccp(void)
{
    size_t k;

    for (k = 0; k + 4 <= sink_len && k + 4 <= sizeof sink; k++)
        if (memcmp(sink + k, "iCCP", 4) == 0)
            return 1;
    return 0;
}

/* png_write_info of an iCCP profile of `len` bytes whose header says
 * `stated` and whose byte 8 is `cls`. Returns 0 for a header written with
 * the chunk, -1 for one written without, and else the jump value 7, with the
 * message in last_error. */
static int write_info_with_iccp(size_t len, png_uint_32 stated, png_byte cls)
{
    png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, jumping_error, record_warning);
    png_infop wi = png_create_info_struct(w);
    png_byte *profile = calloc(1, len);
    int rc;

    if (!profile)
        return -2;
    if (len >= 4) {
        profile[0] = stated >> 24;
        profile[1] = stated >> 16;
        profile[2] = stated >> 8;
        profile[3] = stated;
    }
    if (len > 8)
        profile[8] = cls;
    sink_len = 0;
    last_error[0] = 0;
    png_set_write_fn(w, NULL, sink_write, NULL);
    png_set_IHDR(w, wi, 1, 1, 8, PNG_COLOR_TYPE_GRAY, PNG_INTERLACE_NONE,
        PNG_COMPRESSION_TYPE_BASE, PNG_FILTER_TYPE_BASE);
    png_set_iCCP(w, wi, "k", PNG_COMPRESSION_TYPE_BASE, profile, (png_uint_32)len);
    TRY(rc, png_write_info(w, wi));
    png_destroy_write_struct(&w, &wi);
    free(profile);
    if (rc == 0 && !sink_has_iccp())
        return -1;
    return rc;
}

static void check_write_iccp_lengths(void)
{
    int rc;

    rc = write_info_with_iccp(131, 131, 0);
    CHECK("a 131-byte iCCP profile is too short to write", rc == 7 &&
        strcmp(last_error, "ICC profile too short") == 0 && !sink_has_iccp());
    rc = write_info_with_iccp(132, 132, 0);
    CHECK("a 132-byte iCCP profile is written", rc == 0);
    rc = write_info_with_iccp(133, 133, 0);
    CHECK("a 133-byte iCCP profile whose header says 133 is written", rc == 0);
    rc = write_info_with_iccp(134, 133, 0);
    CHECK("an iCCP profile longer than its header says is an error", rc == 7 &&
        strcmp(last_error, "Incorrect data in iCCP") == 0 && !sink_has_iccp());
    rc = write_info_with_iccp(133, 133, 4);
    CHECK("a profile of class 4 or above must be a multiple of 4 bytes", rc == 7 &&
        strcmp(last_error, "ICC profile length invalid (not a multiple of 4)") == 0 && !sink_has_iccp());
    rc = write_info_with_iccp(100, 1000, 0);
    CHECK("a short profile is too short whatever its header says", rc == 7 &&
        strcmp(last_error, "ICC profile too short") == 0 && !sink_has_iccp());
    rc = write_info_with_iccp(4, 4, 0);
    CHECK("a 4-byte iCCP profile is too short", rc == 7 &&
        strcmp(last_error, "ICC profile too short") == 0 && !sink_has_iccp());
    rc = write_info_with_iccp(1, 0, 0);
    CHECK("a 1-byte iCCP profile is too short without its header being read", rc == 7 &&
        strcmp(last_error, "ICC profile too short") == 0 && !sink_has_iccp());
}

static void run_checks(void)
{
    check_version();
    check_lifecycle();
    check_version_mismatch();
    check_errors();
    check_jmpbuf_size();
    check_benign();
    check_ihdr();
    check_limits();
    check_valid();
    check_crc_action();
    check_io();
    check_simple_chunks();
    check_palette_chunks();
    check_colour_chunks();
    check_icc_and_cicp();
    check_text();
    check_exif_splt();
    check_zero_length();
    check_malloc_family();
    check_unknown_chunks();
    check_keep_and_alloc();
    check_byte_helpers();
    check_callbacks_and_gamma();
    check_calibration();
    check_write_app_warnings();
    check_unknown_location_fallback();
    check_unknown_critical_chunk();
    check_crc_policy();
    check_crc_switch_in_callback();
    check_zero_chrm_with_rgb_to_gray();
    check_getter_setter_aliasing();
    check_zlib_input_lifetime();
    check_info_decoder_separate();
    check_png_image_free_after_failed_read();
    check_write_keywords();
    check_null_png_ptr_error();
    check_default_warning_text();
    check_set_counts_near_int_max();
    check_write_iccp_lengths();
}

/* A sanitizer's runtime starts before main and may leave errno set itself
 * (ENOENT on aarch64, with no library loaded), so under ASan, which every
 * build of ci/sanitize.sh has, the errno check measures the runtime. */
#if defined(__SANITIZE_ADDRESS__)
#define SMOKE_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define SMOKE_ASAN 1
#endif
#endif

int main(void)
{
#ifndef SMOKE_ASAN
    /* Loading the library leaves errno as the loader found it: 0 at the
     * start of main. Read first, before any call can set it (#118). */
    int errno_at_main = errno;

    CHECK("loading the library leaves errno at 0", errno_at_main == 0);
#endif
    run_checks();
    if (tests_run == 0)
        return 77;

    printf("\n%d/%d tests passed\n", tests_passed, tests_run);
    return tests_passed == tests_run ? 0 : 1;
}
