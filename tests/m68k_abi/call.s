| The other side of each rule about calls, written by hand.
	.text

| void grab(...): the words above the return address, a0, a1 and sp as they came in.
	.globl grab
grab:
	move.l %a0,gregs
	move.l %a1,gregs+4
	move.l %sp,%d0
	and.l #3,%d0
	move.l %d0,gregs+8
	lea 4(%sp),%a0
	lea gbuf,%a1
	moveq #15,%d0
1:	move.l (%a0)+,(%a1)+
	dbra %d0,1b
	rts

| u32 spmod(void): sp mod 4 before the call.
	.globl spmod
spmod:
	move.l %sp,%d0
	addq.l #4,%d0
	and.l #3,%d0
	rts

| void call_saved(void (*f)(void)): every register set, f called, every register noted.
	.globl call_saved
call_saved:
	movem.l %d2-%d7/%a2-%a6,-(%sp)
	fmovem.x %fp2-%fp7,-(%sp)
	move.l 120(%sp),%a0
	move.l %a0,target
	fmove.l #100,%fp0
	fmove.l #101,%fp1
	fmove.l #102,%fp2
	fmove.l #103,%fp3
	fmove.l #104,%fp4
	fmove.l #105,%fp5
	fmove.l #106,%fp6
	fmove.l #107,%fp7
	movem.l pattern,%d0-%d7/%a0-%a6
	pea 1f
	move.l target,-(%sp)
	rts
1:	movem.l %d0-%d7/%a0-%a6,after
	lea after+60,%a0
	fmove.l %fp0,(%a0)+
	fmove.l %fp1,(%a0)+
	fmove.l %fp2,(%a0)+
	fmove.l %fp3,(%a0)+
	fmove.l %fp4,(%a0)+
	fmove.l %fp5,(%a0)+
	fmove.l %fp6,(%a0)+
	fmove.l %fp7,(%a0)+
	fmovem.x (%sp)+,%fp2-%fp7
	movem.l (%sp)+,%d2-%d7/%a2-%a6
	rts

| void clobber(void): a callee that spoils all that it may.
	.globl clobber
clobber:
	move.l #0xdeadbeef,%d0
	move.l %d0,%d1
	move.l %d0,%a0
	move.l %d0,%a1
	fmove.l #-1,%fp0
	fmove.l #-1,%fp1
	rts

| void call_ret(void (*f)(void)): what f leaves in d0, d1, a0, a1, fp0, and in the
| memory that a1 pointed to.
	.globl call_ret
call_ret:
	move.l 4(%sp),%a0
	move.l %a2,-(%sp)
	move.l %a0,%a2
	move.l #0xaaaaaaaa,%d0
	lea retbuf,%a1
	moveq #7,%d1
1:	move.l %d0,(%a1)+
	dbra %d1,1b
	move.l %d0,%d1
	move.l %d0,%a1
	lea retbuf,%a0			| where a struct result goes
	fmove.l #-7,%fp0
	jsr (%a2)
	movem.l %d0-%d1/%a0-%a1,ret
	fmove.x %fp0,ret+16
	move.l (%sp)+,%a2
	rts

| int *two_pointers(void): d0 and a0 differ, so C shows which it reads.
	.globl two_pointers, two_ints
two_pointers:
two_ints:
	lea in_a0,%a0
	move.l #in_d0,%d0
	rts

| double asm_double(void) answers in fp0; d0 and d1 hold something else.
	.globl asm_double, asm_float
asm_double:
asm_float:
	fmove.l #42,%fp0
	moveq #13,%d0
	moveq #13,%d1
	rts

| struct { int a, b; } asm_pair(void): the result where a0 points.
	.globl asm_pair
asm_pair:
	move.l #5,(%a0)
	move.l #6,4(%a0)
	moveq #13,%d0
	moveq #13,%d1
	rts

| A caller of the variadic C function total(), pushing by hand:
| total("idqc3", -2, 1.5, 0x0000000100000002LL, 'x', a struct of 3 bytes)
	.globl asm_variadic
asm_variadic:
	move.l #0x00414243,-(%sp)	| the struct, low bytes of its slot
	pea -120
	move.l #2,-(%sp)
	move.l #1,-(%sp)
	move.l #0,-(%sp)
	move.l #0x3ff80000,-(%sp)
	pea -2
	pea format
	jbsr total
	lea 32(%sp),%sp
	rts

	.data
	.align 2
format:	.asciz "idqcs"
	.align 2
pattern:
	.long 0xd0d0d0d0,0xd1d1d1d1,0xd2d2d2d2,0xd3d3d3d3,0xd4d4d4d4,0xd5d5d5d5,0xd6d6d6d6,0xd7d7d7d7
	.long 0xa0a0a0a0,0xa1a1a1a1,0xa2a2a2a2,0xa3a3a3a3,0xa4a4a4a4,0xa5a5a5a5,0xa6a6a6a6
	.globl in_d0, in_a0
in_d0:	.long 10
in_a0:	.long 20
	.section .bss
	.align 4
	.globl gbuf, gregs, after, ret, retbuf
gbuf:	.space 64
gregs:	.space 12
after:	.space 92
ret:	.space 28
retbuf:	.space 32
target:	.space 4
