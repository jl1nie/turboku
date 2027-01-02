/* System calls, errors, signals and the memory a program may use. */
#include "lib.h"

void pipe_raw(void), fork_raw(void), sync_icache(void *, int), raise_kept(int, int), handler();
extern u32 hstack[8], hback, hcontext[11], hcount, after[17];
extern u8 hcode[20];

struct sigaction { void (*handler)(); u32 mask[4]; int flags; };

static char buf[64];

/* What the last call left, noted before writing it makes another. */
static struct result was;
static void show(const char *name)
{
	was = r;
	put(name);
	put(": carry="), num(was.carry);
	put(" d0="), num(was.d0);
}

int cmain(void)
{
	u32 p, q, top;
	int fd, i, mib[2], page = 0, len = 4, status = 0, kept, pid, fds[2];
	struct sigaction act;
	const char *name = "ku-probe.tmp";

	sys(5, "/no/such/file", 0, 0);
	show("open-missing"), put(" d1="), hex(was.d1, 8), put(" a0="), hex(was.a0, 8), put("\n");
	sys(3, 99, buf, 1);
	show("read-bad-fd"), put("\n");
	sys(4, 1, (void *)4, 1);
	show("write-bad-address"), put("\n");

	sys(10, name);
	fd = sys(5, name, 0x0a02, 0600);  /* O_RDWR|O_CREAT|O_EXCL */
	line("open-new-carry", r.carry);
	was = r;
	line("a0-kept-on-success", was.a0 == 0x11111111);
	line("d1-kept-on-success", was.d1 == 0x22222222);
	sys(5, name, 0x0a02, 0600);
	show("open-exclusive-again"), put("\n");
	sys(4, fd, "0123456789abcdef", 16);
	/* lseek(fd, pad, offset (64 bits), whence) and the offset back in d0:d1. */
	sys(199, fd, 0, 0, 4, 0);
	show("lseek"), put(" d1="), num(was.d1), put("\n");
	sys(3, fd, buf, 3);
	put("read-after-lseek="), put(buf), put("\n");
	/* pread(fd, buf, n, pad, offset) */
	buf[3] = 0;
	sys(173, fd, buf, 3, 0, 0, 10);
	put("pread-at-10="), put(buf), put("\n");
	/* __syscall(quad code, args): the code in the low half. */
	sys(198, 0, 199, fd, 0, 0, 0, 2);
	show("__syscall-lseek-end"), put(" d1="), num(was.d1), put("\n");
	sys(198, 0, 20);
	line("__syscall-getpid-carry", r.carry);

	pipe_raw();
	line("pipe-carry", r.carry);
	fds[0] = r.d0, fds[1] = r.d1;
	sys(4, fds[1], "through", 7);
	buf[sys(3, fds[0], buf, 16)] = 0;
	put("pipe-read-end-is-d0="), put(buf), put("\n");
	pid = sys(20);
	fork_raw();
	p = r.d0;
	was = r;
	if (sys(20) != pid)
		sys(1, was.d0 == 0 && was.d1 == 77 && !was.carry ? 3 : 4);
	line("fork-in-parent-carry", was.carry);
	line("fork-in-parent-d1", was.d1);
	sys(7, -1, &status, 0, 0);
	line("wait4-gives-the-child", r.d0 == p);
	line("child-has-d0-zero-and-d1-kept", status >> 8);

	/* mmap(addr, len, prot, flags, fd, pad, offset (64 bits)) */
	p = sys(197, 0, 100, 3, 0x1002, -1, 0, 0, 0);
	line("mmap-anon-carry", r.carry);
	line("mmap-page-aligned", (p & 4095) == 0);
	line("mmap-reads-zero", *(u32 *)p == 0);
	q = sys(197, 0, 16, 1, 2, fd, 0, 0, 0);
	line("mmap-file-carry", r.carry);
	put("mmap-file="), put((char *)q), put("\n");
	/* Code written, made runnable and called. */
	((u32 *)p)[0] = 0x702a4e75;  /* moveq #42,%d0; rts */
	sys(74, p, 4096, 5);
	line("mprotect-carry", r.carry);
	sync_icache((void *)p, 4);
	line("written-code-answers", ((int (*)(void))p)());
	sys(73, p, 4096);
	line("munmap-carry", r.carry);

	mib[0] = 6, mib[1] = 7;
	sys(202, mib, 2, &page, &len, 0, 0);
	line("hw.pagesize", page);
	/* break(addr): the new end, not the increase. */
	{
		extern char end[];
		top = ((u32)end + 8191) & ~8191;
		sys(17, top + 8192);
		show("break"), put("\n");
		*(u32 *)(top + 4092) = 0x12345678;
		line("break-memory", *(u32 *)(top + 4092) == 0x12345678);
		line("bss-end-above-text", (u32)end > (u32)cmain);
	}

	act.handler = handler;
	for (i = 0; i < 4; i++)
		act.mask[i] = 0;
	act.flags = 0;
	sys(291, 30, &act, 0);  /* SIGUSR1 */
	line("sigaction-carry", r.carry);
	raise_kept(pid, 30);
	line("handler-ran", hcount);
	line("handler-arg-signal", hstack[1]);
	line("handler-arg-code", hstack[2]);
	line("handler-context-above-frame", hstack[3] > hstack[1] && hstack[3] != 0);
	bytes("sigreturn-code", hcode, 18);
	line("context-onstack", hcontext[0]);
	line("context-pc-in-text", hcontext[5] > (u32)cmain - 8192 && hcontext[5] < (u32)cmain + 8192);
	line("context-ps-supervisor", hcontext[6] & 0x2000);
	line("context-mask", hcontext[7]);
	for (kept = 0, i = 1; i < 15; i++) {
		u32 was = i < 8 ? 0xd0d0d0d0 + i * 0x01010101 : 0xa0a0a0a0 + (i - 8) * 0x01010101;
		if (after[i] == was)
			kept++;
	}
	line("registers-kept-over-signal", kept);
	line("fp-kept-over-signal", after[15] == 100 && after[16] == 105);

	sys(6, fd);
	sys(10, name);
	line("unlink-carry", r.carry);
	return 0;
}
