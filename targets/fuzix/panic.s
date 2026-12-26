; X holds a text: write it to the error output, then end with 255.
panic.: tfr x,u
1:      lda ,x+
        bne 1b
        leax -1,x
        pshs u
        tfr x,d
        subd ,s
        pshs d
        pshs u,d        ; a place for a return address, the text, its length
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
        ldb #255
        bra halt.
eol.:   fcb 10
