; Runs first: clears the variables, then main. A run in the emulator ends at halt.
; A line with a word and ? is there only if the program has that: irq, firq, or any of these.
start.: leax bss.,pcr
1:      cmpx #end.
        bhs 2f
        clr ,x+
        bra 1b
2:
irq?    ldd #HANDLER
irq?    std $fff8
firq?   ldd #HANDLER
firq?   std $fff6
firq?   andcc #$bf      ; from here on they come, once a device is allowed to
irq?    andcc #$ef
args?   ldd #0          ; there are none
        bsr main
any?    orcc #$50
halt.:  bra halt.
