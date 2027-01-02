/* Calls between C and hand-written code. */
#include "lib.h"
#include <machine/stdarg.h>

extern u32 gbuf[16], gregs[3], after[23], ret[7], retbuf[8];
extern int in_d0, in_a0;
void grab(), call_saved(void (*)(void)), clobber(void), call_ret(), asm_variadic(void);
u32 spmod(void);
int *two_pointers(void);
int two_ints(void);
double asm_double(void);
float asm_float(void);

struct s1 { char a; };
struct s2 { char a, b; };
struct s3 { char a, b, c; };
struct s4 { char a, b, c, d; };
struct s5 { char a[5]; };
struct s6 { short a, b, c; };
struct s8 { int a, b; };
struct s12 { int a, b, c; };
struct f1 { float a; };
struct d1 { double a; };

struct s8 asm_pair(void);
static struct s1 v1 = {1};
static struct s2 v2 = {1, 2};
static struct s3 v3 = {1, 2, 3};
static struct s4 v4 = {1, 2, 3, 4};
static struct s5 v5 = {{1, 2, 3, 4, 5}};
static struct s6 v6 = {0x0102, 0x0304, 0x0506};
static struct s8 v8 = {0x01020304, 0x05060708};
static struct s12 v12 = {1, 2, 3};
static struct f1 vf = {1.5f};
static struct d1 vd = {1.5};

static char rc(void) { return -2; }
static short rs(void) { return -3; }
static int ri(void) { return 0x01020304; }
static long long rq(void) { return 0x0102030405060708LL; }
static void *rp(void) { return (void *)0x0badcafe; }
static float rf(void) { return 1.5f; }
static double rd(void) { return 1.5; }
static long double rx(void) { return 1.5; }
static struct s1 r1(void) { return v1; }
static struct s2 r2(void) { return v2; }
static struct s3 r3(void) { return v3; }
static struct s4 r4(void) { return v4; }
static struct s5 r5(void) { return v5; }
static struct s6 r6(void) { return v6; }
static struct s8 r8(void) { return v8; }
static struct s12 r12(void) { return v12; }
static struct f1 rsf(void) { return vf; }
static struct d1 rsd(void) { return vd; }

static void show(const char *name, void *f)
{
	call_ret((void (*)())f);
	put(name);
	put(": d0="), hex(ret[0], 8);
	put(" d1="), hex(ret[1], 8);
	put(" a0="), ret[2] == (u32)retbuf ? put("mem") : hex(ret[2], 8);
	put(" fp0="), hex(ret[4], 8), hex(ret[5], 8), hex(ret[6], 8);
	put(" mem="), hex(retbuf[0], 8), hex(retbuf[1], 8), hex(retbuf[2], 8);
	put("\n");
}

/* Enough work to need every register. */
static volatile int k[16] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16};
static volatile double w[8] = {1, 2, 3, 4, 5, 6, 7, 8};
static volatile int *vp[4] = {&k[0], &k[1], &k[2], &k[3]};
static volatile int sink;
static void heavy(void)
{
	int a = k[0], b = k[1], c = k[2], d = k[3], e = k[4], f = k[5], g = k[6], h = k[7], i = k[8], j = k[9];
	double p = w[0], q = w[1], s = w[2], t = w[3], u = w[4], v = w[5], x = w[6];
	volatile int *m = vp[0], *n = vp[1], *o = vp[2], *y = vp[3];
	clobber();
	sink = a + b * c + d * e + f * g + h * i + j + *m + *n + *o + *y;
	sink += (int)(p * q + s * t + u * v + x);
	sink += a + b + c + d + e + f + g + h + i + j + (int)(p + q + s + t + u + v + x);
}

int total(const char *f, ...)
{
	va_list ap;
	int n = 0;
	va_start(ap, f);
	for (; *f; f++)
		if (*f == 'i' || *f == 'c')
			put(" "), num(-va_arg(ap, int));
		else if (*f == 'd')
			put(" "), num((int)(va_arg(ap, double) * 10));
		else if (*f == 'q') {
			long long q = va_arg(ap, long long);
			put(" "), num((u32)(q >> 32)), put(":"), num((u32)q);
		} else {
			struct s3 s = va_arg(ap, struct s3);
			put(" "), num(s.a), num(s.b), num(s.c);
		}
	va_end(ap);
	put("\n");
	return n;
}

static void args(const char *name, int words)
{
	bytes(name, gbuf, 4 * words);
}

#define ALIGN(name, type) \
	do { struct { char c; type t; } x; \
		put(name ": size "), num(sizeof(type)); \
		put(" at "), num((char *)&x.t - &x.c); \
		put(" struct "), num(sizeof x), put("\n"); } while (0)

static volatile int odd = 3;
static void use(char *p) { sink += p[0]; }
static u32 sp_odd(void) { char a[3]; a[0] = 0; use(a); return spmod(); }
static u32 sp_char(char x) { char a = x; use(&a); return spmod(); }
static u32 sp_alloca(void) { char *a = __builtin_alloca(odd); a[0] = 0; use(a); return spmod(); }

int cmain(void)
{
	int i, kept, scratch;

	/* Arguments, as C passes them. */
	grab((char)-1, (short)-2, 3, 0x0102030405060708LL, (void *)0x0badcafe);
	args("char short int longlong pointer", 6);
	grab(1.5f, 1.5, (long double)1.5);
	args("double double longdouble (with no prototype)", 7);
	{
		void (*g)(float, int) = (void (*)(float, int))grab;
		g(1.5f, 7);
		args("float int (prototype)", 2);
	}
	{
		void (*g)(char, short, int) = (void (*)(char, short, int))grab;
		g(-1, -2, 7);
		args("char short int (prototype)", 3);
	}
	grab(v1, v2, v3, v4);
	/* What C does not set is not shown: it may be anything. */
	gbuf[0] &= 0xff, gbuf[1] &= 0xffff, gbuf[2] &= 0xffffff;
	args("struct1 struct2 struct3 struct4", 4);
	grab(v5, v6, v8);
	gbuf[1] &= 0xff000000, gbuf[3] &= 0xffff0000;
	args("struct5 struct6 struct8", 6);
	grab(v12, vf, vd);
	args("struct12 struct-float struct-double", 6);
	{
		struct s8 (*g)(int) = (struct s8 (*)(int))grab;
		struct s8 x = g(9);
		line("struct-result-address-in-a0-on-the-stack", gregs[0] > (u32)&x - 256 && gregs[0] < (u32)&x + 256);
		args("struct-result-first-argument", 1);
		sink += x.a;
	}
	{
		struct s8 x = asm_pair();
		line("c-reads-struct-from-a0-address", x.a == 5 && x.b == 6);
	}

	/* Results, as C leaves them. */
	show("char", rc);
	show("short", rs);
	show("int", ri);
	show("longlong", rq);
	show("pointer", rp);
	show("float", rf);
	show("double", rd);
	show("longdouble", rx);
	show("struct1", r1);
	show("struct2", r2);
	show("struct3", r3);
	show("struct4", r4);
	show("struct5", r5);
	show("struct6", r6);
	show("struct8", r8);
	show("struct12", r12);
	show("struct-float", rsf);
	show("struct-double", rsd);
	line("c-reads-pointer-from-a0", *two_pointers() == in_a0);
	line("c-reads-pointer-from-d0", *two_pointers() == in_d0);
	line("c-reads-int-from-d0", two_ints() == (int)&in_d0);
	line("c-reads-double-from-fp0", asm_double() == 42 && asm_float() == 42);

	/* Registers. */
	call_saved(heavy);
	for (kept = 0, scratch = 0, i = 0; i < 15; i++) {
		u32 was = i < 8 ? 0xd0d0d0d0 + i * 0x01010101 : 0xa0a0a0a0 + (i - 8) * 0x01010101;
		if (after[i] == was)
			kept |= 1 << i;
	}
	for (i = 0; i < 8; i++)
		if (after[15 + i] == 100 + i)
			kept |= 1 << (16 + i);
	put("kept:");
	for (i = 0; i < 24; i++)
		if (i != 0 && i != 1 && i != 8 && i != 9 && i != 16 && i != 17 && kept & 1 << i)
			put(i < 8 ? " d" : i < 16 ? " a" : " fp"), num(i & 7);
	put("\n");
	{
		int a = k[0], b = k[1], c = k[2];
		double d = w[3], e = w[4];
		volatile int *p = vp[2];
		clobber();
		line("c-survives-clobber-of-d0-d1-a0-a1-fp0-fp1", a == 1 && b == 2 && c == 3 && d == 4 && e == 5 && p == &k[2]);
	}

	/* Variadic: C as the callee of hand-written pushes. */
	put("variadic:");
	asm_variadic();
	put("variadic-from-c:");
	total("idqcs", -2, 1.5, 0x0000000100000002LL, (char)-'x', v3);

	/* Types. */
	ALIGN("char", char);
	ALIGN("short", short);
	ALIGN("int", int);
	ALIGN("long", long);
	ALIGN("longlong", long long);
	ALIGN("float", float);
	ALIGN("double", double);
	ALIGN("longdouble", long double);
	ALIGN("pointer", void *);
	ALIGN("struct3", struct s3);
	ALIGN("struct5", struct s5);
	ALIGN("struct6", struct s6);
	line("char-is-signed", (char)-1 < 0);
	{
		struct { u32 a : 3, b : 7; } bits = {0};
		bits.a = 5, bits.b = 0x41;
		bytes("bitfields-3-7", &bits, sizeof bits);
	}
	line("sp-mod-4-odd-local", sp_odd());
	line("sp-mod-4-char-local", sp_char(1));
	line("sp-mod-4-alloca-3", sp_alloca());
	return 0;
}
