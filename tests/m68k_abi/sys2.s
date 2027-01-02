| System calls that need more than C can say.
	.text

| pipe_raw, fork_raw: d0 and d1 as the kernel leaves them, into r; d1 was 77.
	.globl pipe_raw, fork_raw
pipe_raw:
	moveq #42,%d0
	jra 1f
fork_raw:
	moveq #2,%d0
1:	moveq #77,%d1
	trap #0
	movem.l %d0-%d1,r
	scs %d1
	and.l #1,%d1
	move.l %d1,r+12
	rts

| void sync_icache(void *p, int n): what m68k_sync_icache of libm68k does.
	.globl sync_icache
sync_icache:
	move.l 8(%sp),%d1
	move.l 4(%sp),%a1
	move.l #0x80000004,%d0
	trap #12
	rts

| void raise_kept(int pid, int sig): registers set, a signal raised by kill, registers noted.
	.globl raise_kept
raise_kept:
	movem.l %d2-%d7/%a2-%a6,-(%sp)
	move.l 52(%sp),-(%sp)
	move.l 52(%sp),-(%sp)
	subq.l #4,%sp
	movem.l pattern,%d1-%d7/%a0-%a6
	fmove.l #100,%fp0
	fmove.l #105,%fp5
	moveq #37,%d0
	trap #0
	movem.l %d0-%d7/%a0-%a6,after
	fmove.l %fp0,after+60
	fmove.l %fp5,after+64
	lea 12(%sp),%sp
	movem.l (%sp)+,%d2-%d7/%a2-%a6
	rts

| void handler(int sig, int code, struct sigcontext *scp): notes the stack it was given and
| the code it returns to, then spoils every register that C may and some that it keeps.
	.globl handler
handler:
	move.l %sp,%a0
	lea hstack,%a1
	move.l (%a0),%d0
	move.l %d0,hback
	moveq #7,%d0
1:	move.l (%a0)+,(%a1)+
	dbra %d0,1b
	move.l hback,%a0
	subq.l #6,%a0
	lea hcode,%a1
	moveq #17,%d0
2:	move.b (%a0)+,(%a1)+
	dbra %d0,2b
	move.l 12(%sp),%a0
	lea hcontext,%a1
	moveq #10,%d0
3:	move.l (%a0)+,(%a1)+
	dbra %d0,3b
	addq.l #1,hcount
	movem.l %d2-%d7/%a2-%a6,-(%sp)
	movem.l zero,%d0-%d7/%a0-%a6
	fmove.l #0,%fp0
	fmove.l #0,%fp5
	movem.l (%sp)+,%d2-%d7/%a2-%a6
	rts

	.data
	.align 2
pattern:
	.long 0xd1d1d1d1,0xd2d2d2d2,0xd3d3d3d3,0xd4d4d4d4,0xd5d5d5d5,0xd6d6d6d6,0xd7d7d7d7
	.long 0xa0a0a0a0,0xa1a1a1a1,0xa2a2a2a2,0xa3a3a3a3,0xa4a4a4a4,0xa5a5a5a5,0xa6a6a6a6
	.section .bss
	.align 4
	.globl hstack, hback, hcode, hcontext, hcount, after
zero:	.space 60
hstack:	.space 32
hback:	.space 4
hcode:	.space 20
hcontext: .space 44
hcount:	.space 4
after:	.space 68
