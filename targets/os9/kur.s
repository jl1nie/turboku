; kur: runs a program for FUZIX under NitrOS-9 Level 2.
;
; A module of OS-9 at the top of a process whose memory begins at 0. It loads the program
; to $0100, where FUZIX would, and answers its `swi`, which are calls of FUZIX, with calls
; of OS-9. OS9.md tells why it is so. `os9 n` is swi2 and the number behind it.
;
;   kur PROGRAM words...     any program
;   NAME words...            /dd/lib/ku/NAME, when the module has another name than kur
;
; ku-link can put a program behind it, and that is one module with the name of the program.
; own. begins with 0 there, and then says where in the module the program is.
;
; $0000 is ours: variables, then the stack that is used while a call is answered.
map     equ 0           ; 16: for each number of FUZIX the path of OS-9 and what it is, or $ff
kid     equ 16          ; 16: the same for a child that was forked and has not begun
opts    equ 32          ; 19: how the terminal was before the keys came one by one
brk     equ 51          ; the end of the program's memory
name    equ 53          ; names that were changed for a while: see usr
name2   equ 55
frame   equ 57          ; the stack of the program: what swi has put there
back    equ 59          ; frame, of the fork
in      equ 61          ; between fork and execve
raw     equ 62
vmin    equ 63          ; a read of keys waits until there is one
child   equ 64          ; who gets ^C when this one does not want it
deaf    equ 65
pn      equ 66          ; a path
done    equ 67          ; 8: children that have ended and nobody asked for: number, code
t       equ 75          ; 4: a long number
p1      equ 79
p2      equ 81
p3      equ 83
head    equ 85          ; 12: the start of the file
size    equ 97          ; of the file
mul     equ 99
last    equ 100
vtime   equ 101         ; 0: a read of keys only takes what is there
high    equ 102         ; the end of what is ours: the module is above
image   equ 104         ; the program is in the module, here; or 0
from    equ 106         ; where in its file it is
top     equ 256
; what a path is, above its number
DIR     equ $10
TEXT    equ $20         ; its lines end with CR on the disk, and with LF here
TTY     equ $40
PIPE    equ $80

mod.:   fdb $87cd
        fdb end.-mod.
        fdb own.-mod.
        fcb $11,$81     ; a program for the 6809; many can use it
        fcb 0           ; what makes the header right
        fdb start.-mod.
        fdb $e000       ; all below
own.:   rmb 8           ; the name is put here
; ---- the start ----
; X: the words, D: how many bytes, up to Y.
start.: lds #top
        pshs d,x
        ldx #0
        clra
1:      sta ,x+
        cmpx #last
        bne 1b
        lda #$ff
        ldx #map
1:      sta ,x+
        cmpx #map+16
        bne 1b
        clra
        ldd mod.+11,pcr
        std <high
        clra
1:      lbsr kind
        bcs 2f
        ldx #map
        stb a,x
2:      inca
        cmpa #3
        bne 1b
        leax sig.,pcr
        ldu #0
        os9 $09         ; F$Icpt
        leax gate.,pcr
        lda #1
        os9 $0e         ; F$SSWI
        puls d,x
        ldu #$100
        stu <brk
        leay d,x
        sty <p2
        cmpd #0
        beq words.
        ldb ,x
        cmpb #1
        bhi words.
; From another one of these: 0, the file, then the words, each with 0 at its end. With 1 in
; place of 0, path 2 is what the program knows as 3, and 2 is the same as 1.
        bne 1f
        ldb <2
        stb <3
        ldb #$ff
        stb <2
        lda <1
        cmpa #$ff
        beq 1f
        pshs a
        anda #15
        os9 $82
        bcs 2f
        puls b
        andb #$f0
        pshs b
        ora ,s+
        sta <2
        bra 1f
2:      puls b
1:      leax 1,x
        stx <p1
1:      lda ,x+
        bne 1b
        pshs x
        ldx <p1
        lbsr look
        bcs die.
        puls x
        ldd <p2
        pshs x
        subd ,s++
        bra run.
; From the shell: words up to a CR.
words.: pshs x
        ldd mod.+4,pcr
        leay mod.,pcr
        leay d,y        ; our name
        tst own.,pcr
        beq 2f
        ldd ,y
        cmpd #$6b75     ; "ku"
        bne 1f
        lda 2,y
        cmpa #$f2       ; "r", the last letter
        beq 4f
1:      leax at.,pcr
1:      lda ,x+
        sta ,u+
        bne 1b
        leau -1,u
2:      lda ,y+
        pshs a
        anda #$7f
        sta ,u+
        puls a
        tsta
        bpl 2b
        clr ,u+
4:      puls x
3:      cmpx <p2        ; the next word
        beq 7f
        lda ,x+
        cmpa #32
        beq 3b
        cmpa #13
        beq 7f
4:      cmpa #$22       ; between quotes a blank is a letter
        bne 6f
5:      cmpx <p2
        beq 8f
        lda ,x+
        cmpa #13
        beq 8f
        cmpa #$22
        beq 9f
        sta ,u+
        bra 5b
6:      sta ,u+
9:      cmpx <p2
        beq 8f
        lda ,x+
        cmpa #13
        beq 8f
        cmpa #32
        bne 4b
        clr ,u+
        bra 3b
8:      clr ,u+
7:      ldx #$100
        tfr u,d
        subd #$100
        bne 1f
        ldb #216        ; nothing to run
        bra die.
1:      pshs d
        tst own.,pcr
        bne 1f
        ldd own.+1,pcr
        leax mod.,pcr
        leax d,x
        stx <image
        lbsr check
        bra 2f
1:      lbsr look
2:      bcs die.
        puls d
        ldx #$100
run.:   lbsr args
        lbra load
; B: a mistake.
die.:   cmpb #200
        bhs 1f
        ldb #234        ; not a program
1:      os9 $06         ; the shell says what it is
at.:    fcb $2f,$64,$64,$2f,$6c,$69,$62,$2f,$6b,$75,$2f,0       ; /dd/lib/ku/
; A signal, B. 1 only wakes.
sig.:   clra
        tfr a,dp
        cmpb #1
        beq 2f
        tst <deaf
        beq 1f
        lda <child
        beq 2f
        os9 $08         ; F$Send
2:      rti
1:      lbsr calm
        os9 $06
; ---- a call ----
gate.:  clra
        tfr a,dp
        sts <frame
        lds #top
        andcc #$af
        ldu <frame
        ldb 2,u
        ldx 4,u
        cmpb #243
        beq swi3.
        cmpb #56
        bhs none.
        leay calls.,pcr
        aslb
        leay b,y
        ldd ,y
        beq none.
        leay calls.,pcr
        jsr d,y
        bcs 1f
        ldu <frame
        std 4,u
        clra
        clrb
        bra 2f
; Not a call of FUZIX, which has the vector in memory: swi3 goes to X from now on.
swi3.:  lda #3
        os9 $0e         ; F$SSWI
        ldu <frame
        clra
        clrb
        bra 2f
none.:  ldb #38
1:      bsr wrong
        ldu <frame
        clra
2:      std 1,u
        lbsr named
        orcc #$50
        lds <frame
        rti
; B: a mistake of OS-9, or already one of FUZIX. What FUZIX calls it.
wrong:  cmpb #200
        blo 3f
        leax table.,pcr
1:      lda ,x++
        beq 2f
        pshs b
        cmpa ,s+
        bne 1b
2:      ldb -1,x
3:      rts
table.: fcb 216,2,215,2,235,2,214,13,203,9,201,9,218,17,248,28,226,10,200,24,207,12,237,12,242,30,253,16,0,5
calls.: fdb exit-calls.,open-calls.,close-calls.,rename-calls.,0,0,unlink-calls.,read-calls. ; 0
        fdb write-calls.,seek-calls.,0,0,0,chmod-calls.,0,stat-calls.                   ; 8
        fdb 0,dup-calls.,getpid-calls.,0,0,0,0,exec-calls.                              ; 16
        fdb 0,0,0,0,0,ioctl-calls.,sbreak-calls.,sbrk-calls.                            ; 24
        fdb fork-calls.,0,0,signal-calls.,dup2-calls.,0,0,0                             ; 32
        fdb pipe-calls.,0,times-calls.,0,0,0,0,0                                                   ; 40
        fdb 0,0,0,mkdir-calls.,0,0,0,wait-calls.                                        ; 48
; ---- names ----
; X: a name. /usr/... becomes /dd/..., where it is, until the call is over.
usr:    pshs d
        ldd ,x
        cmpd #$2f75
        bne 1f
        ldd 2,x
        cmpd #$7372
        bne 1f
        lda 4,x
        cmpa #$2f
        bne 1f
        ldd <name
        beq 2f
        stx <name2
        bra 3f
2:      stx <name
3:      ldd #$2f64
        std 1,x
        lda #$64
        sta 3,x
        leax 1,x
1:      puls d,pc
; They are again what they were.
named:  ldx <name
        beq 1f
        bsr 2f
        ldx <name2
        beq 1f
        bsr 2f
        ldx #0
        stx <name
        stx <name2
        rts
1:      stx <name
        rts
2:      ldd #$7573
        std 1,x
        lda #$72
        sta 3,x
        rts
; X: a name. A: TEXT when it ends with .ku or .toml, or 0.
text:   pshs b,x
1:      lda ,x+
        bne 1b
        tfr x,d
        subd 1,s
        cmpd #7
        bhs 2f
        cmpd #4
        blo 3f
        bra 4f
2:      ldd -6,x
        cmpd #$2e74     ; .t
        bne 4f
        ldd -4,x
        cmpd #$6f6d     ; om
        bne 4f
        lda -2,x
        cmpa #$6c
        beq 5f
4:      ldd -4,x
        cmpd #$2e6b     ; .k
        bne 3f
        lda -2,x
        cmpa #$75
        bne 3f
5:      lda #TEXT
        puls b,x,pc
3:      clra
        puls b,x,pc
; ---- files ----
; A: a path. B: the same with what it is; carry when it is not open.
kind:   pshs a,x
        leas -32,s
        tfr s,x
        clrb
        os9 $8d         ; SS.Opt
        bcs 9f
        ldb ,x
        beq 1f
        cmpb #2
        beq 2f
        clrb
        bra 3f
1:      ldb #TTY
        bra 3f
2:      ldb #PIPE
3:      orb 32,s
        andcc #$fe
9:      leas 32,s
        puls a,x,pc
; X: a number of FUZIX. A: its path, B: what it is, X: where that is noted.
path:   cmpx #16
        bhs 8f
        tfr x,d
        ldx #map
        tst <in
        beq 1f
        ldx #kid
1:      abx
        lda ,x
        cmpa #$ff
        beq 8f
        tfr a,b
        anda #15
        andb #$f0
        sta <pn
        andcc #$fe
        rts
8:      ldb #9
        orcc #1
        rts
; B: a path with what it is. D: the lowest number that is free, which has it now.
put:    ldx #map
1:      lda ,x+
        cmpa #$ff
        beq 2f
        cmpx #map+16
        bne 1b
        andb #15
        tfr b,a
        os9 $8f
        ldb #24
        orcc #1
        rts
2:      stb ,-x
        tfr x,d         ; map is at 0
        andcc #$fe
        rts
; Bits of FUZIX for the owner and for the others, D. B: those of OS-9.
modes:  pshs d
        aslb
        rola
        aslb
        rola            ; A: the owner's
        anda #7
        bsr turn
        sta ,s
        lda 1,s
        anda #7
        bsr turn
        asla
        asla
        asla
        ora ,s
        tfr a,b
        leas 2,s
        rts
; A: three bits, the other way round.
turn:   pshs a
        clra
        lsr ,s
        rola
        lsr ,s
        rola
        lsr ,s
        rola
        leas 1,s
        rts
open:   tst ,x
        beq 9f
        bsr text
        lbsr usr
        pshs a,x        ; what it is, the name
        ldd 14,u
        andb #3
        incb
        stb <mul        ; how, for OS-9
        bita #1
        beq 2f
        ldd 16,u
        bsr modes
        lda <mul
        os9 $83         ; I$Create
        bcc 4f
        cmpb #218       ; there already
        bne 8f
        lda 14,u
        bita #2
        bne 8f
2:      ldx 1,s
        lda <mul
        os9 $84         ; I$Open
        bcc 3f
        cmpb #214       ; a folder?
        bne 8f
        lda <mul
        cmpa #1
        bne 8f
        lda #$81
        ldx 1,s
        os9 $84
        bcs 8f
        ldb #DIR
        stb ,s
        bra 4f
9:      ldb #2
        orcc #1
        rts
8:      leas 3,s
        orcc #1
        rts
3:      sta <pn
        ldb 14,u
        bitb #4
        beq 4f
        ldx #0          ; nothing stays of what was in it
        ldu #0
        ldb #2
        os9 $8e         ; SS.Size
        bcs 7f
        ldu <frame
4:      sta <pn
        ldb 15,u
        bitb #4
        beq 5f
        ldb #2
        os9 $8d
        bcs 7f
        os9 $88         ; behind what is there
        bcs 7f
5:      lbsr kind
        bcs 7f
        orb ,s
        leas 3,s
        lbra put
7:      pshs b
        lda <pn
        os9 $8f
        puls b
        bra 8b
close:  lbsr path
        bcs 1f
        ldb #$ff
        stb ,x
        tst <in
        bne 2f
        os9 $8f
        bcs 1f
2:      clra
        clrb
1:      rts
dup:    lbsr path
        bcs 1f
        pshs b
        os9 $82
        puls b          ; the carry stays
        bcs 2f
        pshs a
        orb ,s+
        lbra put
2:      ldb #24
        orcc #1
1:      rts
dup2:   lbsr path
        bcs 1b
        pshs a,b
        ldx 14,u
        cmpx #16
        bhs 7f
        cmpx 4,u
        beq 6f
        tfr x,d
        ldx #map
        tst <in
        beq 2f
        ldx #kid
        abx
        puls d
        pshs a
        orb ,s+
        stb ,x
        bra 5f
2:      abx
        lda ,x
        cmpa #$ff
        beq 3f
        anda #15
        os9 $8f
        lda #$ff
        sta ,x
3:      lda ,s
        os9 $82
        bcs 8f
        ora 1,s
        sta ,x
6:      leas 2,s
5:      ldd 14,u
        andcc #$fe
        rts
7:      ldb #9
8:      leas 2,s
        orcc #1
        rts
unlink: lbsr usr
        os9 $87
        bcs 1f
ok:     clra
        clrb
1:      rts
mkdir:  lbsr usr
        ldd 14,u
        lbsr modes
        orb #$80
        os9 $85
        bcc ok
        rts
chmod:  lbsr usr
        lda #1
        os9 $84
        bcs 1b
        sta <pn
        ldd 14,u
        lbsr modes
        clra
        tfr d,x
        lda <pn
        ldb #$1c        ; SS.Attr
        os9 $8e
        pshs b,cc
        os9 $8f
        puls b,cc
        bcc ok
        rts
getpid: os9 $0c
        tfr a,b
        clra
        rts
; X: a number of FUZIX, then where the distance is and from where.
seek:   lbsr path
        bcs 1b
        ldx #0
        ldu #0
        ldy <frame
        ldb 17,y
        beq 2f
        cmpb #1
        beq 1f
        ldb #2          ; SS.Size
        bra 3f
1:      ldb #5          ; SS.Pos
3:      os9 $8d
        bcs 9f
2:      ldy 14,y
        tfr u,d
        addd 2,y
        std 2,y
        tfr d,u
        tfr x,d
        adcb 1,y
        adca ,y
        bmi 8f
        std ,y
        tfr d,x
        lda <pn
        os9 $88
        bcc ok
9:      rts
8:      ldb #22
        orcc #1
        rts
; ---- reading and writing ----
write:  lbsr path
        bcs 9b
        ldy 16,u
        beq ok
        ldx 14,u
        bitb #TTY
        bne wtty
        bitb #TEXT
        bne 1f
plain:  os9 $8a
        bcs 9b
        tfr y,d
        rts
1:      ldd 16,u
        bsr swap
        ldx 14,u
        ldy 16,u
        lda <pn
        os9 $8a
        pshs y,b,cc
        ldx 14,u
        ldd 16,u
        bsr swap
        puls b,cc
        puls d          ; the carry stays, and with it B is no longer needed
        bcc 3f
        ldb #245
        orcc #1
3:      rts
; X, D: LF becomes CR there, and CR becomes LF.
swap:   leay d,x
        pshs y
1:      cmpx ,s
        beq 3f
        lda ,x+
        cmpa #13
        bhi 1b
        beq 2f
        cmpa #10
        bne 1b
        lda #13
        sta -1,x
        bra 1b
2:      lda #10
        sta -1,x
        bra 1b
3:      puls y,pc
; To a terminal: a CR before each LF, unless the program wants none.
wtty:   tst <raw
        bne plain
        tfr y,d
        leay d,x
        sty <p2
1:      stx <p1
2:      cmpx <p2
        beq 3f
        lda ,x+
        cmpa #10
        bne 2b
        leax -1,x
        bsr 5f
        bcs 4f
        leax eol.,pcr
        ldy #2
        lda <pn
        os9 $8a
        bcs 4f
        ldx <p3
        leax 1,x
        bra 1b
3:      bsr 5f
        bcs 4f
        ldd 16,u
4:      rts
5:      stx <p3
        tfr x,d
        subd <p1
        beq 6f
        tfr d,y
        ldx <p1
        lda <pn
        os9 $8a
6:      rts
eol.:   fcb 13,10
read:   lbsr path
        bcs 4b
        ldy 16,u
        lbeq ok
        ldx 14,u
        bitb #TTY
        bne rtty
        bitb #PIPE
        bne 1f
        pshs b
        os9 $89
        puls a          ; the carry stays
        bcs 8f
        bita #TEXT
        bne 2f
        bita #DIR
        bne dirs
        tfr y,d
        andcc #$fe
        rts
1:      ldy #1          ; more would wait until all of it is there
        os9 $89
        bcs 8f
        ldd #1
        rts
2:      tfr y,d         ; CR becomes LF
        leay d,x
        sty <p2
        pshs d
        bra 4f
3:      lda ,x+
        cmpa #13
        bne 4f
        lda #10
        sta -1,x
4:      cmpx <p2
        bne 3b
        puls d
        andcc #$fe
        rts
8:      cmpb #211
        lbeq ok
        orcc #1
        rts
; Lines, with what the terminal does to them; or keys.
rtty:   tst <raw
        bne 1f
        os9 $8b
        bcs 8b
        tfr y,d
        leax d,x
        lda -1,x
        cmpa #13
        bne 2f
        lda #10
        sta -1,x
2:      tfr y,d
        andcc #$fe
        rts
1:      ldb #10         ; times one or two ticks, about 0.2 s
        pshs b
2:      lda <pn
        ldb #1          ; SS.Ready
        os9 $8d
        bcc 3f
        lda <vmin
        ora <vtime
        beq 5f
        ldx #2          ; 1 would not wait at all
        os9 $0a
        tst <vmin
        bne 2b
        dec ,s
        bne 2b
5:      leas 1,s
        lbra ok
3:      leas 1,s
        clra
        cmpd 16,u
        bls 4f
        ldd 16,u
4:      tfr d,y
        ldx 14,u
        lda <pn
        os9 $89
        bcs 8b
        tfr y,d
        rts
; X, Y bytes: entries of a folder. OS-9 has the name, its last letter with bit 7, and three
; bytes for the place; FUZIX has two bytes for the place and then the name.
dirs:   pshs y
        tfr y,d
        leay d,x
        sty <p2
1:      ldd <p2
        pshs x
        subd ,s++
        cmpd #32
        blo 9f
        ldd 30,x
        tst ,x
        bne 2f
        clra
        clrb
        bra 3f
2:      cmpd #0
        bne 3f
        ldd #1
3:      pshs d
        ldb #28
4:      lda b,x
        leay b,x
        sta 2,y
        decb
        bpl 4b
        puls d
        std ,x
        clr 31,x
        leay 2,x
        leax 32,x
        tst ,y          ; nothing is there, not even a last letter
        beq 1b
5:      lda ,y+
        bpl 5b          ; there is one: nothing else is as long
        anda #$7f
        sta -1,y
        pshs x
6:      cmpy ,s
        bhs 7f
        clr ,y+
        bra 6b
7:      leas 2,s
        bra 1b
9:      puls d
        andcc #$fe
        rts
; ---- what is known of a file ----
stat:   lbsr usr
        pshs x
        lda #1
        os9 $84
        bcc 1f
        cmpb #214
        bne 2f
        ldx ,s
        lda #$81
        os9 $84
        bcc 1f
2:      orcc #1
        puls x,pc
1:      leas -14,s      ; and the name, no longer needed: 16
        sta <pn
        tfr s,x
        ldy #16
        ldb #15         ; SS.FD
        os9 $8d
        pshs cc
        os9 $8f
        puls cc
        bcc 3f
        clr ,s          ; no disk
        clr 9,s
        clr 10,s
        clr 11,s
        clr 12,s
3:      ldx <frame
        ldx 14,x
        ldb #34
4:      clr ,x+
        decb
        bne 4b
        leax -34,x
        lda ,s          ; the owner's bits
        anda #7
        lbsr turn
        pshs a
        lda 1,s
        lsra
        lsra
        lsra
        anda #7
        lbsr turn
        pshs a
        asla
        asla
        asla
        ora ,s+
        tfr a,b
        clra
        pshs d
        lda 2,s
        ldb #64
        mul
        addd ,s++
        leas 1,s
        tst ,s
        bmi 5f
        ora #$80
        bra 6f
5:      ora #$40
6:      std 4,x
        ldb 8,s
        stb 7,x
        ldd 9,s
        std 14,x
        ldd 11,s
        std 16,x
        lda 4,s         ; no date
        beq 7f
        leay 3,s
        clr <p3
        lbsr epoch
        ldd <t
        std 18,x
        std 22,x
        std 26,x
        ldd <t+2
        std 20,x
        std 24,x
        std 28,x
7:      leas 16,s
        lbra ok
; OS-9 does not know who has used the processor: the clock's time is given as the program's
; own, in ticks of 1/50 s, and 0 as that of the system. The ticks are only in the memory
; of the system, at D.Time. Without F$CpyMem there are whole seconds.
times:  leas -7,s
        tfr s,u
        ldb #8
        ldx #0          ; block 0 is that memory
1:      pshs x
        decb
        bne 1b
        tfr s,d
        ldx #$28        ; D.Time of Level 2
        ldy #7
        os9 $1b         ; F$CpyMem
        leas 16,s
        bcc 2f
        tfr s,x
        os9 $15         ; F$Time
        lda #50
        sta 6,s
2:      tfr s,y
        lda 5,s
        sta <p3
        bsr epoch
        lda #50
        ldb #50
        subb 6,s        ; it counts down
        lbsr more
        leas 7,s
        ldx <frame
        ldx 4,x
        ldb #5
3:      ldu #0          ; the second and the fourth are the system's
        ldy #0
        bitb #1
        beq 4f
        ldu <t
        ldy <t+2
4:      stu ,x++
        sty ,x++
        decb
        bne 3b
        lbra ok
; Y: year from 1900, month, day, hour, minute. p3: seconds. t: seconds from 1970.
epoch:  pshs x
        ldb ,y
        subb #69
        lsrb
        lsrb            ; days that leap years before it had
        clra
        pshs d
        lda ,y
        suba #70
        ldb #73
        mul
        pshs d          ; times 5
        aslb
        rola
        aslb
        rola
        addd ,s++
        addd ,s++
        pshs d
        leax months.,pcr
        ldb 1,y
        decb
        aslb
        abx
        ldd ,x
        addd ,s++
        pshs d
        lda ,y
        anda #3
        bne 1f
        lda 1,y
        cmpa #3
        blo 1f
        ldd ,s
        addd #1
        std ,s
1:      ldb 2,y
        decb
        clra
        addd ,s++
        std <t+2
        clra
        clrb
        std <t
        lda #24
        ldb 3,y
        bsr more
        lda #60
        ldb 4,y
        bsr more
        lda #60
        ldb <p3
        bsr more
        puls x,pc
months.: fdb 0,31,59,90,120,151,181,212,243,273,304,334
; t = t * A + B
more:   sta <mul
        ldx #t+4
1:      pshs b
        lda ,-x
        ldb <mul
        mul
        addb ,s+
        adca #0
        stb ,x
        tfr a,b
        cmpx #t
        bne 1b
        rts
; Only within one folder: OS-9 has no call for it, so the entry is written anew.
rename: lbsr usr
        stx <p1
        ldx 14,u
        lbsr usr
        stx <p2
        bsr slash       ; p2 on: Y the last part
        sty <p3
        ldx <p1
        bsr slash
        tfr y,d
        subd <p1
        pshs d,y        ; length of the folder; the old name
        ldd <p3
        subd <p2
        cmpd ,s
        bne 8f
        ldx <p1
        ldy <p2
1:      cmpx 2,s
        beq 2f
        lda ,x+
        cmpa ,y+
        beq 1b
8:      leas 4,s
        ldb #18         ; another folder
        orcc #1
        rts
2:      ldx <p1
        lda #1
        os9 $84
        bcc 1f
        cmpb #214
        bne 9f
        ldx <p1
        lda #$81        ; a folder
        os9 $84
        bcs 9f
1:      leas -32,s      ; where its name is, in the folder
        tfr s,x
        clrb
        os9 $8d
        ldx 26,x
        ldy 28,s
        leas 32,s
        stx <t
        sty <t+2
        os9 $8f
        ldx 2,s
        ldy <p3
3:      lda ,x+
        ldb ,y+
        pshs a
        eorb ,s+
        andb #$df
        bne 4f
        tsta
        bne 3b
        bra 5f          ; the same name, but for small and capital letters
4:      ldx <p2         ; what had the new name goes
        os9 $87
        bcc 5f
        cmpb #216
        bne 9f
5:      ldy <p3
        leax dot.,pcr
        ldd ,s
        beq 6f
        clr -1,y        ; the folder alone; "/x" is a device
        ldx <p2
        cmpd #1
        beq 9f
6:      lda #$82
        os9 $84
        pshs d,cc
        ldd 3,s
        beq 7f
        ldb #$2f
        stb -1,y
7:      puls d,cc
        bcs 9f
        sta <pn
        leas -29,s
        tfr s,x
        ldb #29
        pshs b
1:      lda ,y+
        beq 2f
        sta ,x+
        dec ,s
        bne 1b
2:      lda -1,x
        ora #$80        ; the last letter
        sta -1,x
        puls b
        tstb
        beq 4f
3:      clr ,x+
        decb
        bne 3b
4:      lda <pn
        ldx <t
        ldu <t+2
        os9 $88
        tfr s,x
        ldy #29
        os9 $8a
        pshs b,cc
        os9 $8f
        puls b,cc
        leas 29,s
        bcs 9f
        leas 4,s
        lbra ok
9:      leas 4,s
        orcc #1
        rts
dot.:   fcb $2e,0
; X: a path. Y: what is behind the last slash.
slash:  tfr x,y
1:      lda ,x+
        beq 2f
        cmpa #$2f
        bne 1b
        tfr x,y
        bra 1b
2:      rts
; ---- memory ----
sbrk:   tfr x,d
        addd <brk
        bcs 8f
        ldy <brk
        bra 1f
sbreak: tfr x,d
        ldy #0
1:      cmpd #$100
        blo 8f
        pshs d
        addd #512
        bcs 7f
        cmpd <frame
        bhi 7f
        puls d
        ldx <brk
        std <brk
        bra 3f
2:      clr ,x+
3:      cmpx <brk
        blo 2b
        tfr y,d
        andcc #$fe
        rts
7:      leas 2,s
        ldb #12
        orcc #1
        rts
8:      ldb #22
        orcc #1
        rts
; ---- the terminal ----
; Lines and echo again, as OS-9 had it.
calm:   tst <raw
        beq 1f
        clr <raw
        pshs d,x,y
        lda <pn
        pshs a
        clra
        bsr tty         ; whatever 0 is now, it is the one that was changed
        puls a
        sta <pn
        puls d,x,y,pc
1:      rts
; A: a path. Exchanges what it does with keys and lines and what is in opts.
tty:    leas -32,s
        tfr s,x
        clrb
        os9 $8d
        bcs 9f
        leax 1,x
        ldy #opts
1:      ldb ,x
        pshs b
        ldb ,y
        stb ,x+
        puls b
        stb ,y+
        cmpy #opts+19
        bne 1b
        tfr s,x
        clrb
        os9 $8e
9:      leas 32,s
        rts
ioctl:  lbsr path
        bcs 9f
        bitb #TTY
        bne 1f
        ldb #25
        orcc #1
        rts
1:      ldx 16,u
        ldb 15,u
        decb
        beq 2f
        cmpb #9
        beq 3f
        cmpb #4
        blo 4f
        ldb #22
        orcc #1
9:      rts
2:      leay how.,pcr
        ldb #20
5:      lda ,y+
        sta ,x+
        decb
        bne 5b
        leas -32,s      ; what Backspace sends
        tfr s,x
        lda <pn
        os9 $8d
        lda 9,x
        leas 32,s
        tst <raw
        beq 6f
        lda <opts+8
6:      ldx 16,u
        sta 10,x
        lbra ok
3:      ldb #$26        ; SS.ScSiz
        os9 $8d
        bcs 7f
        ldu 16,u
        sty ,u
        stx 2,u
        lbra ok
7:      ldu 16,u
        ldd #25
        std ,u
        ldd #80
        std 2,u
        lbra ok
4:      lda 8,x
        sta <vmin
        lda 9,x
        sta <vtime
        lda 7,x
        anda #$10
        bne 6f
        tst <raw
        lbne ok
        ldx #opts       ; nothing is done with any key
5:      clr ,x+
        cmpx #opts+19
        bne 5b
        lda <pn
        bsr tty
        bcs 9b
        inc <raw
        lbra ok
6:      bsr calm
        lbra ok
how.:   fcb $10,2,0,5,0,$be,0,$57,4,0,8,3,21,28,17,19,0,0,0,0
; ---- programs ----
exit:   tfr x,d
        tst <in
        bne 1f
        bsr calm
        os9 $06
1:      ldx #done       ; a child that never was one has ended
        tst ,x
        beq 2f
        leax 2,x
2:      lda #127
        std ,x
        tfr a,b
; The fork gives B to the parent, whose stack is as it was.
born:   ldx <back
        stx <frame
        ldy <brk
        lda #64
        pshs a
1:      ldu ,y++
        stu ,x++
        cmpx <high
        bhs 2f
        dec ,s
        bne 1b
2:      leas 1,s
        clr <in
        clra
        andcc #$fe
        rts
fork:   ldd <frame
        subd <brk
        bcs 8f
        cmpd #640
        blo 8f
        ldx <frame
        stx <back
        ldy <brk        ; nobody uses what is between there and the stack
        lda #64
        pshs a
1:      ldu ,x++
        stu ,y++
        cmpx <high
        bhs 2f
        dec ,s
        bne 1b
2:      leas 1,s
        ldx #map
3:      lda ,x
        sta 16,x
        leax 1,x
        cmpx #map+16
        bne 3b
        inc <in
        lbra ok
8:      ldb #12
        orcc #1
        rts
signal: cmpx #2
        lbne ok
        tst <in
        lbne ok
        lda <deaf
        ldx 14,u
        clr <deaf
        cmpx #1
        bne 1f
        inc <deaf
1:      tfr a,b
        clra
        andcc #$fe
        rts
wait:   ldy #done
1:      lda ,y
        beq 2f
        bsr 7f
        beq 3f
2:      leay 2,y
        cmpy #done+8
        bne 1b
4:      os9 $04         ; F$Wait
        bcs 9f
        tsta
        beq 4b          ; a signal
        cmpa <child
        bne 5f
        clr <child
5:      bsr 7f
        beq 6f
        ldx #done       ; another one: for later
5:      tst ,x
        beq 5f
        leax 2,x
        cmpx #done+6
        blo 5b
5:      std ,x
        bra 4b
3:      ldb 1,y
        clr ,y
6:      ldx 14,u
        beq 8f
        stb ,x
        clr 1,x
8:      tfr a,b
        clra
        andcc #$fe
9:      rts
7:      ldx 4,u         ; equal when A is asked for
        cmpx #$ffff
        beq 8f
        pshs a
        cmpa 5,u
        puls a
8:      rts
pipe:   leax pipe.,pcr
        lda #3
        os9 $84
        bcs 9b
        sta <pn
        ldb #PIPE
        pshs a
        orb ,s+
        lbsr put
        bcs 9b
        ldx 4,u
        std ,x
        lda <pn
        os9 $82
        bcs 9b
        ldb #PIPE
        pshs a
        orb ,s+
        lbsr put
        bcs 9b
        ldx 4,u
        std 2,x
        lbra ok
pipe.:  fcb $2f,$70,$69,$70,$65,0
kur.:   fcb $6b,$75,$f2,13
; X: the name of a program. Opens it: pn, head, size.
look:   lbsr usr
        ldd #0
        std <image
        std <from
        lda #1
        os9 $84
        pshs d,cc
        lbsr named      ; the words are copied from here on
        puls d,cc
        bcs 9f
        sta <pn
        leas -16,s
1:      tfr s,x
        ldy #16
        os9 $89
        bcs 7f
        cmpy #16
        bne 6f
        ldd ,x
        cmpd #$87cd
        bne 2f
        ldd <from       ; a module with a program in it
        bne 6f
        tst 13,x
        bne 6f
        ldd 14,x
        beq 6f
        std <from
        pshs u
        tfr d,u
        ldx #0
        lda <pn
        os9 $88
        puls u
        bcs 7f
        bra 1b
2:      bsr check
        bcs 7f
        leas 16,s
        andcc #$fe
9:      rts
6:      ldb #8
7:      pshs b
        lda <pn
        os9 $8f
        puls b
        leas 16,s
        orcc #1
        rts
; X: the start of a program: head, size.
check:  ldd ,x
        cmpd #$80a8
        bne 6f
        ldd 2,x
        cmpd #$0400
        bne 6f
        lda 4,x         ; 0: it can be anywhere, and moves itself
        cmpa #1
        bhi 6f
        lda 12,x
        sta <head
        ldd 6,x
        addd 8,x
        std <size
        addd 10,x
        std <head+10
        ldd <high       ; room for the stack
        subd #$500
        cmpd <head+10
        blo 5f
        andcc #$fe
        rts
5:      ldb #207
        orcc #1
        rts
6:      ldb #8          ; no program for a 6809
        orcc #1
        rts
exec:   bsr look
        bcs 9b
; The words, one behind another. Nobody uses what is between brk and the stack; what fork
; has kept there stays.
        ldy <brk
        tst <in
        beq 1f
        leay 128,y
        clr ,y
        lda <kid+3
        bsr pipes
        bne 4f
        inc ,y
4:      leay 1,y
        ldx 4,u         ; for the next kur, the file first
        bsr word
        bcs 8f
1:      ldx 14,u
2:      ldd ,x++
        beq 3f
        pshs x
        tfr d,x
        bsr word
        puls x          ; the carry stays
        bcc 2b
8:      lda <pn
        os9 $8f
        ldb #7          ; too many
        orcc #1
        rts
3:      tst <in
        bne spawn
        tfr y,d
        subd <brk
        ldx <brk
        bsr args
        bra load
; A: what is noted of a number. Equal when it is a pipe.
pipes:  cmpa #$ff
        beq 1f
        anda #$f0
        cmpa #PIPE
        rts
1:      tsta
        rts
; X: a word, which goes to Y, unless that comes too near to the stack.
word:   ldd <frame
        subd #40
        pshs d
1:      cmpy ,s
        bhs 2f
        lda ,x+
        sta ,y+
        bne 1b
        leas 2,s
        andcc #$fe
        rts
2:      leas 2,s
        orcc #1
        rts
; X, D: the words. They go to the top, with what a program finds on its stack below them:
; frame.
args:   pshs d
        leay d,x        ; the end
        ldu <high
        ldd ,s
        beq 2f
1:      lda ,-y
        sta ,-u
        pshs y
        cmpx ,s++
        bne 1b
2:      ldx #0
        stu <p3
        pshu x          ; no environment
        stu <p1
        pshu x          ; behind the last word
        ldy <p3
        puls d
        cmpd #0
        beq 4f
1:      leau -2,u       ; a place for each word
2:      lda ,y+
        bne 2b
        cmpy <high
        bne 1b
        stu <p2
        ldy <p3
3:      sty ,u++        ; where it is
5:      lda ,y+
        bne 5b
        cmpy <high
        bne 3b
        ldu <p2
4:      stu <p2
        ldd <p1         ; how many
        subd #2
        subd <p2
        lsra
        rorb
        ldx <p2
        ldy <p1
        pshu y
        pshu x
        pshu d
        stu <frame
        rts
; The program in the module, or the file that look has opened, in the place of what was there.
load:   ldx <image
        beq 1f
        ldd <size
        addd #$100
        pshs d
        ldu #$100
2:      ldd ,x++
        std ,u++
        cmpu ,s
        blo 2b
        leas 2,s
        bra 3f
1:      lda <pn
        ldx #0
        ldu <from
        os9 $88
        bcs 9f
        ldx #$100
        ldy <size
        os9 $89
        bcs 9f
        cmpy <size
        bne 9f
        os9 $8f
3:      ldd <head+10
        addd #$100
        std <brk
        ldd <size
        addd #$100
        tfr d,x
        bra 2f
1:      clr ,x+
2:      cmpx <brk
        blo 1b
        lda #1
        ldb <head
        lds <frame
        ldy #$100       ; where it is
        tfr d,x
        jmp ,x
9:      ldb #244
        lbra die.
; The child begins: words from brk+128 to Y.
spawn:  lda <pn
        os9 $8f
        tfr y,d
        subd <brk
        subd #128
        pshs d
        leas -3,s       ; what 0, 1 and 2 are here
        clra
1:      ldb #$ff
        stb a,s
        tfr a,b
        os9 $82
        bcs 2f
        exg a,b
        stb a,s
        bra 3f
2:      tfr b,a
3:      inca
        cmpa #3
        bne 1b
        clra            ; what they are there
1:      pshs a
        os9 $8f
        ldx #kid
        cmpa #2
        bne 4f
        lda <kid+3      ; for a child that gets one, 3 goes there
        lbsr pipes
        beq 5f
        lda #2
4:      lda a,x
        cmpa #$ff
        bne 2f
        lda ,s          ; closed: a program needs something there
5:      lda <kid+3
2:      anda #15
        cmpa #3
        bhs 3f
        inca
        lda a,s
3:      os9 $82
        puls a
        inca
        cmpa #3
        bne 1b
        ldy 3,s
        ldu <brk
        leau 128,u
        leax kur.,pcr
        lda #$11
        clrb
        os9 $03         ; F$Fork
        pshs a,b,cc
        clra            ; and here again
1:      pshs a          ; behind it: cc, a, b, then the three
        os9 $8f
        adda #4
        lda a,s
        cmpa #$ff
        beq 2f
        pshs a
        os9 $82         ; the lowest that is free, which was just closed
        puls a
        os9 $8f         ; the copy
2:      puls a
        inca
        cmpa #3
        bne 1b
        puls a,b,cc
        leas 5,s
        bcs 9f
        sta <child
        tfr a,b
        lbra born
9:      rts
crc.:   rmb 3
end.:
