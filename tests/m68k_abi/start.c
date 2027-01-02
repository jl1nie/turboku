/* The state at program start. */
#include "lib.h"

extern u32 entry[16];
static int page;

static int same(const char *a, const char *b)
{
	while (*a && *a == *b)
		a++, b++;
	return *a == *b;
}

int cmain(u32 *sp)
{
	u32 *ps = (u32 *)entry[10], *p, argc = sp[0], zero = 0, i, mib[2], len = 4;
	char **argv = (char **)(sp + 1), **envp = argv + argc + 1;

	for (i = 0; i < 15; i++)
		if (i != 10)
			zero |= entry[i];
	line("registers-but-a2-a7-zero", !zero);
	line("sp-mod-4", entry[15] & 3);
	line("argc", argc);
	for (i = 1; i < argc; i++)
		put("argv="), put(argv[i]), put("\n");
	line("argv-ends-with-null", argv[argc] == 0);
	for (i = 0; envp[i]; i++)
		if (same(envp[i], "KU=1"))
			put("env=KU=1\n");
	/* After envp's null: the auxiliary vector, only AT_NULL without ld.so. */
	p = (u32 *)(envp + i + 1);
	line("auxv-type", p[0]);
	line("auxv-value", p[1]);
	put("a2="), hex((u32)ps, 8), put("\n");
	line("a2-is-argv", ps[0] == (u32)argv);
	line("a2-argc", ps[1]);
	line("a2-is-envp", ps[2] == (u32)envp);
	line("strings-above-sp", (u32)argv[0] > (u32)sp && (u32)argv[0] < (u32)ps);
	mib[0] = 6, mib[1] = 7;  /* hw.pagesize */
	sys(202, mib, 2, &page, &len, 0, 0);
	line("pagesize", page);
	line("text-at", (u32)cmain >> 12);
	return 7;
}
