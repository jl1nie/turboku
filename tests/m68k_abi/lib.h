/* What the probes share. No headers: nothing of NetBSD goes into the binaries. */
typedef unsigned int u32;
typedef unsigned char u8;

/* Registers after a trap #0, filled by sys() in lib.s. */
struct result { u32 d0, d1, a0, carry; };
extern struct result r;
u32 sys(int nr, ...);

void put(const char *s);
void hex(u32 v, int digits);
void num(u32 v);
void line(const char *name, u32 v);          /* name=decimal */
void bytes(const char *name, const void *p, int n);  /* name=hex bytes */
void quit(int status);
