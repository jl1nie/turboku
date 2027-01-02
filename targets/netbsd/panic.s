| a0 holds a text: write it to the error output, then end with 255.
panic.: move.l  %a0,%a1
1:      tst.b   (%a1)+
        bne     1b
        sub.l   %a0,%a1
        subq.l  #1,%a1
        pea     (%a1)           | its length, the text, where to, and a place for a return address
        pea     (%a0)
        pea     (2).w
        clr.l   -(%sp)
        moveq.l #4,%d0
        trap    #0
        pea     (1).w
        pea     (eol.).l
        pea     (2).w
        clr.l   -(%sp)
        moveq.l #4,%d0
        trap    #0
        moveq.l #-1,%d0
        jmp     halt.
eol.:   .byte   10
| Ends the program with the low byte of d0.
halt.:  and.l   #255,%d0
        move.l  %d0,-(%sp)
        clr.l   -(%sp)
        moveq.l #1,%d0
        trap    #0
