; D: where the stack is to be; X: who goes on there.
alone:  pshs d
        lds ,s
        jmp ,x
; X: where the way back is kept: the address, S, U, Y.
keep:   puls d
        std ,x
        sts 2,x
        stu 4,x
        sty 6,x
        clrb
        jmp [,x]
back:   lds 2,x
        ldu 4,x
        ldy 6,x
        ldb #1
        jmp [,x]
