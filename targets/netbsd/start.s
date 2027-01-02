| NetBSD leaves at the stack pointer how many arguments there are, then their addresses, a 0, and
| more. Each address becomes a slice, on the stack below that.
args?   move.l  (%sp),%d0       | how many, for main
args?   lea     (4,%sp),%a0
args?   move.l  %d0,%d1
args?   lsl.l   #3,%d1
args?   sub.l   %d1,%sp
args?   move.l  %sp,%a1
args?   move.l  %d0,%d1
args?   bra     3f
args?1: move.l  (%a0)+,%a2
args?   move.l  %a2,(%a1)+
args?2: tst.b   (%a2)+          | up to the 0
args?   bne     2b
args?   sub.l   (-4,%a1),%a2
args?   subq.l  #1,%a2
args?   move.l  %a2,(%a1)+
args?3: subq.l  #1,%d1
args?   bcc     1b
args?   move.l  %sp,%a0
        jsr     main
none?   moveq.l #0,%d0
        jmp     halt.
