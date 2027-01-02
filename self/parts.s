; What ku puts into programs for FUZIX, besides the arithmetic of runtime.rs.
; The header, and what runs before main. The sizes, main (or args) and the clrb behind it (nop
; when main gives a number) are filled in by ku.
start:  fdb $80a8
        fcb 4,0,1,0
        fdb 0
        fdb 0
        fdb 0
        fcb 16,0,0,0
        jsr main
        clrb
halt.:  clra
        tfr d,x
        clrb
        swi
; For a main that gets arguments: as in targets/fuzix/start.s, with the way back below them.
args:   puls y
        ldd ,s
        ldu 2,s
        addd ,s
        ldx ,s
        stx d,u
        pshs d
        tfr u,d
        subd ,s
        tfr d,s
        pshs y
        tfr d,y
1:      pshs y
        cmpu ,s++
        beq 3f
        ldx ,u++
        stx ,y++
2:      lda ,x+
        bne 2b
        tfr x,d
        subd -2,y
        subd #1
        std ,y++
        bra 1b
3:      ldd ,u
        leax 2,s
        jsr main
        rts
; For a board: these run before main when a function for an IRQ or a FIRQ is there, the one for a FIRQ first. They say
; where the interrupt goes and let it come. That is right here, and from there the function is called.
irq:    leax 1f,pcr
        stx $fff8
        andcc #$ef
        jsr main
        orcc #$50
        rts
1:      orcc #$40
        jsr irq!
        rti
firq:   leax 1f,pcr
        stx $fff6
        andcc #$bf
        jsr main
        orcc #$50
        rts
1:      pshs a,b,x
        jsr firq!
        puls a,b,x
        rti
; os.sys: the last value is in D, the others on the stack, the call highest.
sys:    pshs d
        ldd 4,s
        pshs d
        leas -2,s
        ldx 10,s
        ldd 12,s
        swi
        leas 6,s
        cmpd #0
        beq 1f
        exg a,b
        tfr d,x
        ldb #1
1:      rts
; X: a text.
panic:  tfr x,u
1:      lda ,x+
        bne 1b
        leax -1,x
        pshs u
        tfr x,d
        subd ,s
        pshs d
        pshs u,d
        ldx #2
        ldd #8
        swi
        ldd #1
        leau eol.,pcr
        pshs d
        pshs d,u
        ldx #2
        ldd #8
        swi
        ldx #255
        ldd #0
        swi
eol.:   fcb 10
; There is no more stack: see self/link/src/stack.ku.
over:   leax full.,pcr
        jsr panic.
full.:  fcb 115,116,97,99,107,32,111,118,101,114,102,108,111,119,0
; D bytes from X to the address on the stack, which goes.
copy:   pshs y,u
        tfr d,y
        ldu 6,s
1:      lda ,x+
        sta ,u+
        leay -1,y
        bne 1b
        puls y,u
        ldx ,s
        leas 4,s
        jmp ,x
