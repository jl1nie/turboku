; The file FUZIX loads: 16 bytes about it, then the program. FUZIX has cleared the
; variables; on the stack are how many arguments there are and where they are. Above that are the
; addresses and texts of the environment, then the addresses of the arguments, and their texts.
start.: fdb $80a8       ; a FUZIX program
        fcb 4,0         ; for the 6809
        fdb start.      ; the page to load at, no hints
        fdb bss.-start. ; bytes of the file
        fdb 0
        fdb end.-bss.   ; bytes of variables
        fcb 16,0,0,0    ; where it starts; as much memory as there is
args?   ldd ,s          ; each address becomes a slice: these end where the addresses do, so
args?   ldu 2,s         ; they go over what is below them, the environment
args?   addd ,s
args?   ldx ,s
args?   stx d,u         ; how many, for main
args?   pshs d
args?   tfr u,d
args?   subd ,s
args?   tfr d,s
args?   tfr d,y
args?args.: pshs y
args?   cmpu ,s++
args?   beq argd.
args?   ldx ,u++
args?   stx ,y++
args?argl.: lda ,x+     ; up to the 0
args?   bne argl.
args?   tfr x,d
args?   subd -2,y
args?   subd #1
args?   std ,y++
args?   bra args.
args?argd.: ldd ,u
args?   tfr s,x
        bsr main
none?   clrb
halt.:  clra            ; _exit(B)
        tfr d,x
        clrb
        swi
