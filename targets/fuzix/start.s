; The file FUZIX loads: 16 bytes about it, then the program. FUZIX has cleared the
; variables; on the stack are how many arguments there are, where they are, and the
; environment.
start.: fdb $80a8       ; a FUZIX program
        fcb 4,0         ; for the 6809
        fdb start.      ; the page to load at, no hints
        fdb bss.-start. ; bytes of the file
        fdb 0
        fdb end.-bss.   ; bytes of variables
        fcb 16,0,0,0    ; where it starts; as much memory as there is
args?   ldd ,s
args?   ldx 2,s
        bsr main
none?   clrb
halt.:  clra            ; _exit(B)
        tfr d,x
        clrb
        swi
