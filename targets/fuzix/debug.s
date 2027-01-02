; ku-debug: runs a program under the eyes of a debugger. It is for tku.
;
;     ku-debug TABLE PROGRAM words...
;
; The program is as it always is, byte for byte. This one moves to the top of the memory, below
; the words, puts the program at $0100 as the system does, and starts it. Where it has to stop,
; `swi3` is in the place of the instruction, only while it runs. OS9.md and IMPLEMENTATION.md
; tell more.
;
; One instruction by itself: it is copied to `room.` with `swi3` behind it, and runs there. What
; goes elsewhere (branches, calls and returns) is worked out here and never runs. So nothing in
; the program changes for that.
;
; TABLE is what ku-list writes: 0, then where a function begins and where its statements do,
; and so on, and 0 at the end.
;
; To the debugger, on 2: 27, 0, 'D', the 12 bytes that swi3 has put on the stack (CC, A, B, DP,
; X, Y, U, PC), and where the stack was before. From it, on 3: 'k', 'u', what to do (0: go on,
; 1: over calls, 2: into them), 0, and 8 places to stop at, 0 where there is none.
;
; It can be anywhere: all addresses are relative.
start.: fdb $80a8
        fcb 4,0,1,0
        fdb end.-start.
        fdb 0,0
        fcb 16,0,0,0
        ldd ,s
        cmpd #3
        lblo bad.
        ldy 2,s
        ldx 2,y         ; the table
        lbsr open.
        lbne bad.
        stx tab.,pcr
        ldd #2          ; how long it is
        lbsr seek.
        lbne bad.
        ldd place.+2,pcr
        std size.,pcr
        clra
        clrb
        std place.+2,pcr
        lbsr seek.
        ; everything below the words
        tfr s,d
        subd size.,pcr
        subd high.,pcr
        subd #32
        tfr d,u
        cmpu #$1000
        lblo bad.
        leax start.,pcr
        ldy high.,pcr
1:      lda ,x+
        sta ,u+
        leay -1,y
        bne 1b
        tfr u,d
        subd high.,pcr
        addd here.,pcr
        tfr d,x
        jmp ,x
high.:  fdb end.-start.
here.:  fdb moved.-start.
; ---- at the top ----
moved.: ldy 2,s
        tfr s,d
        std words.,pcr
        leas stack.,pcr
        leau end.,pcr   ; the table comes behind
        stu table.,pcr
        ldd size.,pcr
        beq 1f
        ldx tab.,pcr
        lbsr read.
        lbne bad.
1:      stu last.,pcr   ; where a word is free, for the one that is looked for
        ldx tab.,pcr
        lbsr close.
        ldx 4,y         ; the program
        lbsr open.
        lbne bad.
        stx tab.,pcr
        lbsr head.
        cmpd #$87cd     ; one file with kur: the program is inside
        bne 1f
        ldd first.+14,pcr
        std place.+2,pcr
        clra
        clrb
        lbsr seek.
        lbne bad.
        lbsr head.
1:      cmpd #$80a8
        lbne bad.
        ldd first.+6,pcr
        addd #$100
        tfr d,x         ; X: where its variables begin
        addd first.+10,pcr
        std size.,pcr   ; and where they end
        addd #512
        leau start.,pcr
        pshs u
        cmpd ,s++
        lbhs bad.
        ldd first.+10,pcr
        beq 2f
1:      clr ,x+
        cmpx size.,pcr
        blo 1b
2:      ldu #$100
        leay first.,pcr
1:      ldd ,y++
        std ,u++
        cmpu #$110
        bne 1b
        ldd first.+6,pcr
        subd #16
        ldx tab.,pcr
        lbsr read.
        lbne bad.
        ldx tab.,pcr
        lbsr close.
        ; It finds its words as from the system.
        ldx words.,pcr
        ldd 4,x
        std start.-2,pcr
        ldd 2,x
        addd #4
        std start.-4,pcr
        ldd ,x
        subd #2
        std start.-6,pcr
        ; Its registers, below that.
        leau start.-18,pcr
        stu frame.,pcr
        clra
        clrb
        std 2,u
        lda #$80        ; all of them are there
        std ,u
        clra
        std 8,u
        ldd #$100
        std 4,u
        std 6,u
        ldd #$110
        std 10,u
        ldx size.,pcr   ; the end of its memory, as the system knows it
        ldd #30
        swi
        cmpd #0
        lbne bad.
        ; swi3 comes here: OS-9 has a call for that, and in FUZIX the vector is in memory.
        leax trap.,pcr
        ldd #243
        swi
        cmpd #0
        beq 1f
        leax trap.,pcr
        stx $fff2
1:      lbra ask.
bad.:   ldd #26
        pshs d
        leau sorry.,pcr
        pshs d,u
        ldx #2
        ldd #8
        swi
        ldx #126
        lbra exit.
sorry.: fcb $69,$74,$20,$63,$61,$6e,$6e,$6f,$74,$20,$72,$75,$6e,$20,$75,$6e,$64,$65,$72,$20,$74,$6b,$75,$2e,13,10
exit.:  clra
        clrb
        swi
; X: a name. X: its number; not equal when there is none.
open.:  clra
        clrb
        pshs d
        pshs d
        incb
        swi
        leas 4,s
        cmpd #0
        rts
close.: ldd #2
        swi
        rts
; X: a number, D: from where; place.: how far.
seek.:  pshs d,x
        leau place.,pcr
        pshs d,u
        ldd #9
        swi
        leas 4,s
        cmpd #0
        puls d,x
        rts
; X: a number, U: where to, D: how much. U is behind it; not equal when there is less.
read.:  pshs d,x        ; what is left, the number
1:      ldd ,s
        beq 2f
        pshs d
        pshs d,u
        ldx 8,s
        ldd #7
        swi
        leas 6,s
        cmpd #0
        bne 2f
        cmpx #0
        beq 3f
        tfr x,d
        leau d,u
        pshs x
        ldd 2,s
        subd ,s++
        std ,s
        bra 1b
3:      lda #1
2:      puls d,x,pc
; The first 16 bytes. D: the first two.
head.:  leau first.,pcr
        ldx tab.,pcr
        ldd #16
        bsr read.
        ldd first.,pcr
        rts
; ---- it has stopped ----
trap.:  sts frame.,pcr
        leas stack.,pcr
        andcc #$af
        ldu frame.,pcr
        ldd next.,pcr
        beq 1f
        ; The one instruction is done.
        tst seeks.,pcr
        lbne found.
        std 10,u
        clra
        clrb
        std next.,pcr
        tst pulls.,pcr
        lbeq done.
        clr pulls.,pcr
        lbsr back.
        lbra done.
; It ran, and came to a swi3: that of a stop, or the one where calls come back.
1:      ldd 10,u
        subd #2
        std 10,u
        lbsr lift.
        ldx temp.,pcr
        beq tell.
        leay comes.,pcr
        cmpy 10,u
        bne 2f
        stx 10,u
        clra
        clrb
        std temp.,pcr
        lbra done.
2:      ldy depth.,pcr  ; a stop inside of the call: that comes back as always again
        stx ,y
; Tells where, and waits for what to do.
tell.:  ldd #0
        std temp.,pcr
        clr off.,pcr
        tst begun.,pcr
        beq ask.
        leax note.+3,pcr
        ldb #6
1:      ldy ,u++
        sty ,x++
        decb
        bne 1b
        stu ,x
        ldd #17
        leau note.,pcr
        pshs d
        pshs d,u
        ldx #2
        ldd #8
        swi
        leas 6,s
ask.:   leau what.,pcr
        ldx #3
        ldd #20
        lbsr read.
        bne 1f
        ldd what.,pcr
        cmpd #$6b75
        beq 2f
1:      ldx #255        ; nobody is there any more
        lbra exit.
2:      ldu frame.,pcr
        tst begun.,pcr
        bne 3f
        inc begun.,pcr
        lda how.,pcr
        beq 3f
        lda #2          ; to begin with, into main
        sta how.,pcr
3:      tst how.,pcr
        bne one.
        inc off.,pcr
        bra one.
; After one instruction. U: frame.
done.:  ldu frame.,pcr
        tst off.,pcr
        beq 1f
        ldd 10,u
        bsr wants.
        beq tell.
        subd #1
        bsr wants.
        beq one.        ; the second byte of swi3 would be here: one more
        clr off.,pcr
        lbra run.
1:      ldd 10,u
        lbsr begins.
        beq tell.
        bra one.
; D: an address. Equal when it is one to stop at. D stays.
wants.: leax list.,pcr
        ldy #8
1:      cmpd ,x++
        beq 2f
        leay -1,y
        bne 1b
        andcc #$fb
2:      rts
; D: an address. Equal when a statement begins there.
begins.: ldx last.,pcr
        std ,x
        ldx table.,pcr
1:      cmpd ,x++
        bne 1b
        cmpx last.,pcr
        bhi 2f          ; the one behind the end
        ldy -4,x
        beq 1b          ; where a function begins; the statement may be next
        cmpx last.,pcr
        bhi 2f
        orcc #4
        rts
2:      andcc #$fb
        rts
; The same for a function that has statements. One that looks for the stack is called at a place that does this and
; jumps to it: `bsr`, or `cmps` and `blo`, and `jmp` (self/link/src/stack.ku). D: the function itself.
enters.: tfr d,x
        ldb ,x
        cmpb #$8d
        bne 3f
        ldb 2,x
        cmpb #$7e
        bne 4f
        ldd 3,x
        bra 5f
3:      cmpb #$11
        bne 4f
        ldd 4,x         ; blo and how far
        cmpa #$25
        bne 4f
        ldb 6,x
        cmpb #$7e
        bne 4f
        ldd 7,x
        bra 5f
4:      tfr x,d
5:      ldx last.,pcr
        std ,x
        ldx table.,pcr
1:      cmpd ,x++
        bne 1b
        cmpx last.,pcr
        bhi 2b
        ldy -4,x
        bne 1b
        orcc #4
        rts
; ---- one instruction ----
; U: frame. X: behind what was read of it, Y: where it is.
one.:   ldy 10,u
        tfr y,x
        clr page.,pcr
        lda ,x+
        cmpa #$10
        beq 1f
        cmpa #$11
        bne 2f
1:      sta page.,pcr
        lda ,x+
2:      cmpa #$16
        lbeq lbra.
        cmpa #$17
        lbeq lbsr.
        cmpa #$39
        lbeq rts.
        cmpa #$35
        lbeq puls.
        cmpa #$8d
        lbeq bsr.
        cmpa #$0e
        lbeq jmpd.
        cmpa #$7e
        lbeq jmpe.
        cmpa #$6e
        lbeq jmpi.
        cmpa #$9d
        lbeq jsrd.
        cmpa #$bd
        lbeq jsre.
        cmpa #$ad
        lbeq jsri.
        tfr a,b
        andb #$f0
        cmpb #$20
        lbeq branch.
        lbsr length.
        bsr copy.
        ldd #0
        sta pulls.,pcr
; Runs what is in room., whose end is X. Y: what comes after it.
alone.: ldd #$113f
        std ,x
        sty next.,pcr
        leax room.,pcr
        stx 10,u
        lds frame.,pcr
        rti
; The instruction from Y to X goes to room.; X: its end there, Y: its end here. An address
; relative to where it is becomes one relative to there.
copy.:  pshs x
        leax room.,pcr
1:      lda ,y+
        sta ,x+
        cmpy ,s
        bne 1b
        puls y
        ldd index.,pcr  ; how far from the start the byte is that tells how; 0: none
        beq 9f
        pshs u
        leau room.,pcr
        leau d,u
        lda ,u
        bpl 8f
        tfr a,b
        andb #$8f
        cmpb #$8c
        beq 2f
        cmpb #$8d
        bne 8f
        ldd 1,u
        bra 3f
2:      inc ,u          ; two bytes in place of one
        ldb 1,u
        sex
3:      pshs y
        addd ,s++       ; the address that is meant
        leax 3,u
        pshs x
        subd ,s++
        std 1,u
8:      puls u
9:      rts
; X: behind the opcode, A: that. X: behind all of it. index.: see copy.
length.: clr index.,pcr
        clr index.+1,pcr
        tfr a,b
        lsrb
        lsrb
        lsrb
        lsrb
        pshs x
        leax kinds.,pcr
        ldb b,x
        puls x
        bpl 5f
        cmpb #$81
        beq 1f
        cmpb #$82
        beq 2f
        cmpb #$83
        beq 3f
        ; an index: X or so, with more bytes or none
4:      tfr x,d
        pshs y
        subd ,s++
        std index.,pcr
        ldb ,x+
        bpl 9f
        andb #15
        cmpb #8
        beq 7f
        cmpb #12
        beq 7f
        cmpb #9
        beq 8f
        cmpb #13
        beq 8f
        cmpb #15
        beq 8f
9:      rts
1:      cmpa #$1a       ; 1x
        blo 9b
        cmpa #$1d
        beq 9b
7:      leax 1,x
        rts
2:      cmpa #$34       ; 3x
        blo 4b
        cmpa #$38
        blo 7b
        cmpa #$3c
        beq 7b
        rts
3:      anda #15        ; 8x, Cx
        cmpa #3
        beq 8f
        cmpa #12
        beq 8f
        cmpa #14
        bne 7b
8:      leax 2,x
        rts
5:      abx
        rts
kinds.: fcb 1,$81,1,$82,0,0,$80,2,$83,1,$80,2,$83,1,$80,2
; ---- what goes elsewhere ----
; X: behind the opcode.
lbra.:  ldd ,x++
        leax d,x
        lbra go.
lbsr.:  ldd ,x++
        tfr x,y
        leax d,x
        bra call.
bsr.:   ldb ,x+
        tfr x,y
        leax b,x
        bra call.
jmpd.:  bsr direct.
        lbra go.
jmpe.:  ldx ,x
        lbra go.
jmpi.:  lda #1
        bra index1.
jsrd.:  bsr direct.
        bra call.
jsre.:  leay 2,x
        ldx ,x
        bra call.
jsri.:  lda #2
; The address that an index means: leax finds it, as an instruction by itself. A: what then.
index1.: sta seeks.,pcr
        lda #$30
        lbsr length.
        lbsr copy.
        lda #$30
        sta room.,pcr
        ldd 4,u
        std keptx.,pcr
        lbra alone.
; It is in X now. Y: behind the instruction.
found.: ldy next.,pcr
        clra
        clrb
        std next.,pcr
        ldb seeks.,pcr
        clr seeks.,pcr
        ldx 4,u
        decb
        pshs cc
        ldd keptx.,pcr
        std 4,u
        puls cc
        lbeq go.
; A call: X where to, Y where it comes back. The registers move down for the address.
call.:  leau -2,u
        stu frame.,pcr
        pshs x,y
        tfr u,x
        ldb #6
1:      ldy 2,x
        sty ,x++
        decb
        bne 1b
        puls x,y
        sty 12,u
        stx 10,u
        tst off.,pcr
        lbne done.      ; it was only this one
        lda how.,pcr
        cmpa #2
        bne over.
        tfr x,d
        lbsr enters.
        lbeq done.
; It runs until this call is over. Nothing is written into the program for that: the address
; on the stack is another one so long.
over.:  ldd 10,u
        lbsr wants.
        lbeq tell.
        leax 12,u
        stx depth.,pcr
        ldd ,x
        std temp.,pcr
        leay comes.,pcr
        sty ,x
        lbra run.
comes.: fdb $113f
; A jump, to X. To the start of another function it is a call that does not come back here but
; to where this one was called from.
go.:    ldd 10,u
        std was.,pcr
        stx 10,u
        tst off.,pcr
        lbne done.
        lda how.,pcr
        cmpa #1
        lbne done.
        tfr x,d
        lbsr enters.
        lbne done.
        cmpd was.,pcr
        bhi over.
        ; Back: another one when a function begins between.
        ldx table.,pcr
1:      ldd ,x++
        bne 2f
        cmpx last.,pcr
        lbhs done.
        ldd ,x
        cmpd 10,u
        bls 2f
        cmpd was.,pcr
        bls over.
2:      cmpx last.,pcr
        blo 1b
        lbra done.
; What direct means: DP and a byte. X: behind the opcode; Y: behind it all.
direct.: ldb ,x
        leay 1,x
        lda 3,u
        tfr d,x
        rts
rts.:   bsr back.
        lbra done.
; The address on the stack goes to PC; the registers move up.
back.:  ldd 12,u
        std 10,u
        leax 12,u
1:      ldd ,--x
        std 2,x
        cmpx frame.,pcr
        bhi 1b
        leau 2,u
        stu frame.,pcr
        rts
; Registers from the stack, and PC as the last one: that by itself.
puls.:  lda ,x+
        lbpl 1f
        anda #$7f
        beq rts.
        ldb #$35
        exg a,b
        std room.,pcr
        lda #1
        sta pulls.,pcr
        tfr x,y
        leax room.+2,pcr
        lbra alone.
1:      ldd ,y
        std room.,pcr
        tfr x,y
        leax room.+2,pcr
        clr pulls.,pcr
        lbra alone.
; A branch, of two bytes, or of four with $10 in front. The same one here says whether.
branch.: sta test.,pcr
        tst page.,pcr
        bne 1f
        ldb ,x+
        sex
        bra 2f
1:      ldd ,x++
2:      leay d,x        ; when it goes
        lda ,u
        tfr a,cc
test.:  bra 3f
        stx 10,u
        lbra done.
3:      tfr y,x
        lbra go.
; ---- it runs ----
; swi3 to all places where it stops, and what was there is kept.
run.:   leax kept.,pcr
        leay list.,pcr
        lda #8
        pshs a
1:      ldu ,y++
        beq 2f
        ldd -1,u
        cmpd #$113f     ; the stop one byte before comes first
        beq 2f
        ldd ,u
        cmpd #$113f     ; there is one already
        beq 2f
        stu ,x++
        std ,x++
        ldd #$113f
        std ,u
2:      dec ,s
        bne 1b
        leas 1,s
        ldd #0
        std ,x
        stx top.,pcr
        lds frame.,pcr
        rti
; They go again, the last one first. U stays.
lift.:  pshs u
        ldx top.,pcr
1:      leay kept.,pcr
        pshs y
        cmpx ,s++
        beq 2f
        ldd ,--x
        ldu ,--x
        std ,u
        bra 1b
2:      puls u,pc
; ---- what is kept ----
tab.:   fdb 0
size.:  fdb 0
place.: fdb 0,0
words.: fdb 0
table.: fdb 0
last.:  fdb 0
frame.: fdb 0
next.:  fdb 0           ; behind the instruction that runs by itself
depth.: fdb 0           ; where on the stack that was
was.:   fdb 0
index.: fdb 0
keptx.: fdb 0
top.:   fdb 0
seeks.: fcb 0           ; it was for an address: 1 of a jump, 2 of a call
pulls.: fcb 0           ; and PC from the stack after that
off.:   fcb 0           ; only this instruction, then it runs
begun.: fcb 0
page.:  fcb 0
note.:  fcb 27,0,68
        fdb 0,0,0,0,0,0,0
what.:  fdb 0
how.:   fdb 0
list.:  fdb 0,0,0,0,0,0,0,0
temp.:  fdb 0           ; where the call comes back that runs, or 0
kept.:  rmb 38
first.: rmb 16
room.:  rmb 10
        rmb 100
stack.: rmb 0
end.:
