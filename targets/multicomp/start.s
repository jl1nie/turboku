; Runs first: clears the variables, then main. A run in the emulator ends at halt.
start.: leax bss.,pcr
1:      cmpx #end.
        bhs 2f
        clr ,x+
        bra 1b
2:
args?   ldd #0          ; there are none
        bsr main
halt.:  bra halt.
