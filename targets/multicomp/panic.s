; X holds a text: show it on the console, then stop.
panic.: lda ,x+
        beq 2f
1:      ldb $ffd0
        bitb #2
        beq 1b
        sta $ffd1
        bra panic.
2:      ldb $ffd0
        bitb #2
        beq 2b
        ldb #10
        stb $ffd1
        lbra halt.
