; What ku puts into programs for FUZIX, besides the arithmetic of runtime.rs.
; The header, and what runs before main. The sizes, main and the clrb behind it (nop
; when main gives a number) are filled in by ku.
start:  fdb $80a8
        fcb 4,0,1,0
        fdb 0
        fdb 0
        fdb 0
        fcb 16,0,0,0
        ldd ,s
        ldx 2,s
        jsr main
        clrb
        clra
        tfr d,x
        clrb
        swi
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
