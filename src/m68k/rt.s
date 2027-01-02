| What the instructions of the m68k leave open, for the code of every function. Each of these keeps
| all registers but d0, d1, a0 and a1.

| d0 by d1, which may be 0: what fits in d0, the rest in d1.
divu.:  tst.l   %d1
        beq     1f
        divul.l %d1,%d1:%d0
        rts
1:      move.l  %d0,%d1
        moveq.l #-1,%d0
        rts

| The same with signs. The smallest number by -1 would give no answer.
divs.:  tst.l   %d1
        beq     1f
        cmp.l   #-1,%d1
        beq     2f
        divsl.l %d1,%d1:%d0
        rts
1:      move.l  %d0,%d1
        bmi     3f
        moveq.l #-1,%d0
        rts
2:      neg.l   %d0
        moveq.l #0,%d1
        rts
3:      moveq.l #1,%d0
        rts

| An index is outside: says so, with an address in the instruction that called this.
range.: move.l  (%sp),%d0
        subq.l  #2,%d0
        lea     (idx.).l,%a0
        lea     (-40,%sp),%sp
        move.l  %sp,%a1
1:      move.b  (%a0)+,(%a1)+
        bne     1b
        addq.l  #7,%a1          | eight digits, and a 0 behind them
        clr.b   (%a1)
2:      moveq.l #15,%d1
        and.l   %d0,%d1
        cmp.b   #10,%d1
        bcs     3f
        add.b   #39,%d1
3:      add.b   #'0',%d1
        move.b  %d1,-(%a1)
        lsr.l   #4,%d0
        cmp.b   #'$',(-1,%a1)
        bne     2b
        move.l  %sp,%a0
        jsr     panic.
idx.:   .asciz  "index out of range at $"
