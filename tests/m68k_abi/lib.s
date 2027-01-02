| The entry and the system call. The state at entry is kept for start.c.
	.text
	.globl _start
_start:
	movem.l %d0-%d7/%a0-%a7,entry
	move.l %sp,%a3
	move.l %a3,-(%sp)
	jbsr cmain
	move.l %d0,-(%sp)
	jbsr quit

| u32 sys(int nr, ...): the number in d0, the arguments where C has put them. The kernel
| reads them from 4(sp), so the word at (sp) is not one of them.
	.globl sys
sys:
	move.l (%sp)+,%a1
	move.l (%sp),%d0
	move.l #0x11111111,%a0		| to show what is left of them
	move.l #0x22222222,%d1
	ori.b #1,%ccr			| the kernel is to clear it
	trap #0
	movem.l %d0-%d1/%a0,r		| movem leaves the carry alone
	scs %d1
	and.l #1,%d1
	move.l %d1,r+12
	jmp (%a1)

	.section .bss
	.align 4
	.globl r, entry
r:	.space 16
entry:	.space 64

| Without this note the kernel does not take the file for a program of NetBSD (ENOEXEC).
	.section .note.netbsd.ident,"a"
	.align 4
	.long 7, 4, 1
	.ascii "NetBSD\0\0"
	.long 199905
