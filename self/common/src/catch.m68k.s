| a0: where the way back is kept: the address, then d2 to d7 and a2 to sp.
keep:   move.l  (%sp)+,%d0
        move.l  %d0,(%a0)
        movem.l %d2-%d7/%a2-%a6/%sp,(4,%a0)
        move.l  %d0,%a1
        moveq.l #0,%d0
        jmp     (%a1)
back:   movem.l (4,%a0),%d2-%d7/%a2-%a6/%sp
        move.l  (%a0),%a1
        moveq.l #1,%d0
        jmp     (%a1)
