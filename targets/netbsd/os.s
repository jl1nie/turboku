| Calls of NetBSD: the number in d0, the values on the stack behind a place for a return address. An
| error is told by the carry and is in d0 then, as the result is else.
sys:    move.l  (8,%sp),-(%sp)
        move.l  (8,%sp),-(%sp)
        move.l  %d1,-(%sp)
        clr.l   -(%sp)
        and.l   #0xffff,%d0
        trap    #0
        lea     (16,%sp),%sp
        bcs     1f
        moveq.l #0,%d1          | Ok(d0)
        rts
1:      moveq.l #1,%d1          | Err(d0)
        rts
| A place in a file has 64 bits, with a word before it.
seek:   move.l  (8,%sp),-(%sp)
        move.l  (8,%sp),-(%sp)
        move.l  %d1,-(%sp)
        clr.l   -(%sp)
        move.l  %d0,-(%sp)
        clr.l   -(%sp)
        move.l  #199,%d0
        trap    #0
        lea     (24,%sp),%sp
        bcs     1f
        move.l  %d1,%d0         | the low half
        moveq.l #0,%d1
        rts
1:      moveq.l #1,%d1
        rts
| The two ends of a pipe go to where a0 leads.
pipe:   moveq.l #42,%d0
        trap    #0
        bcs     1f
        move.l  %d0,(%a0)+
        move.l  %d1,(%a0)
        moveq.l #0,%d1
        rts
1:      moveq.l #1,%d1
        rts
| Where the variables of the program end.
brk0:   lea     (_end).l,%a0
        move.l  %a0,%d0
        rts
| wait4 has a fourth value.
wait:   clr.l   -(%sp)
        clr.l   -(%sp)
        pea     (%a0)
        move.l  %d0,-(%sp)
        clr.l   -(%sp)
        moveq.l #7,%d0
        trap    #0
        lea     (20,%sp),%sp
        bcs     1f
        moveq.l #0,%d1
        rts
1:      moveq.l #1,%d1
        rts
