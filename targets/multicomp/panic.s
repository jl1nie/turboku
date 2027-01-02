; X holds a text: show it on the console, then stop.
panic.:
any?    orcc #$50
1:      lda ,x+
        beq 3f
2:      ldb $ffd0
        bitb #2
        beq 2b
        sta $ffd1
        bra 1b
3:      ldb $ffd0
        bitb #2
        beq 3b
        ldb #10
        stb $ffd1
        lbra halt.
