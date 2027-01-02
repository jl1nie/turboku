#include "lib.h"

void put(const char *s)
{
	int n = 0;
	while (s[n])
		n++;
	sys(4, 1, s, n);
}

void hex(u32 v, int digits)
{
	char b[9];
	int i;
	for (i = digits; i--; v >>= 4)
		b[i] = "0123456789abcdef"[v & 15];
	b[digits] = 0;
	put(b);
}

void num(u32 v)
{
	char b[12];
	int i = 11;
	b[i] = 0;
	do
		b[--i] = '0' + v % 10;
	while (v /= 10);
	put(b + i);
}

void line(const char *name, u32 v)
{
	put(name);
	put("=");
	num(v);
	put("\n");
}

void bytes(const char *name, const void *p, int n)
{
	int i;
	put(name);
	put("=");
	for (i = 0; i < n; i++) {
		if (i && !(i & 3))
			put(" ");
		hex(((const u8 *)p)[i], 2);
	}
	put("\n");
}

void quit(int status)
{
	sys(1, status);
}
