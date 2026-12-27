//! Arithmetic the 6809 lacks. Only the routines a program uses are linked.

pub const HELPERS: &[(&str, &str)] = &[
    // D * X -> D (low word). Changes X? No: X is kept.
    ("__mul16", "
        pshs d,x
        lda 1,s
        ldb 3,s
        mul
        std ,--s        ; low product
        lda 2,s
        ldb 5,s
        mul
        addb ,s
        stb ,s
        lda 3,s
        ldb 4,s
        mul
        addb ,s
        tfr b,a
        ldb 1,s
        leas 4,s
        puls x,pc
    "),
    // B / A -> B, remainder in A. Division by zero gives 255.
    ("__div8", "
        pshs a
        lda #8
        pshs a
        clra
1:      aslb
        rola
        bcs 2f
        cmpa 1,s
        blo 3f
2:      suba 1,s
        incb
3:      dec ,s
        bne 1b
        leas 2,s
        rts
    "),
    // D / X -> D, remainder in X.
    ("__div16", "
        cmpx #256
        bhs 5f
        ; byte divisor: two byte steps, the remainder stays in A
        pshs d,x
        tfr a,b
        clra
        cmpb 3,s
        blo 4f          ; high quotient is 0
        leax ,x
        beq 9f
        bsr 8f
        stb ,s
        ldb 1,s
        bsr 8f
        bra 3f
        ; by zero: all ones, and D remains
9:      ldx ,s
        ldd #-1
        leas 4,s
        rts
4:      clr ,s
        tfr b,a
        ldb 1,s
        bsr 8f
3:      exg a,b         ; A quotient low, B remainder
        sta 1,s
        clra
        tfr d,x
        puls d
        leas 2,s
        rts
        ; A:B by the divisor, B becomes the quotient
8:      ldx #8
1:      aslb
        rola
        bcs 2f
        cmpa 5,s
        blo 7f
2:      suba 5,s
        incb
7:      leax -1,x
        bne 1b
        rts
        ; word divisor: the quotient fits a byte
5:      pshs x
        ldx #8
        pshs b
        tfr a,b
        clra
1:      asl ,s
        rolb
        rola
        bcs 2f
        cmpd 1,s
        blo 3f
2:      subd 1,s
        inc ,s
3:      leax -1,x
        bne 1b
        tfr d,x
        puls b
        clra
        leas 2,s
        rts
    "),
    // Signed: quotient toward zero, remainder with the sign of the dividend.
    ("__divs16", "
        pshs d
        tsta
        bpl 1f
        coma
        negb
        sbca #-1
1:      pshs x
        tst ,s
        bpl 2f
        pshs d
        ldd #0
        subd 2,s
        tfr d,x
        puls d
2:      lbsr __div16
        pshs x
        tst 4,s
        bpl 3f
        pshs d
        ldd #0
        subd 2,s
        std 2,s
        puls d
3:      pshs a
        lda 3,s
        eora 5,s
        bpl 4f
        puls a
        coma
        negb
        sbca #-1
        bra 5f
4:      puls a
5:      puls x
        leas 4,s
        rts
    "),
    // Unsigned D * X -> X:D (32 bits, high word in X).
    ("__umul32", "
        pshs d,x
        lda 1,s
        ldb 3,s
        mul
        pshs d
        lda 2,s
        ldb 4,s
        mul
        pshs d          ; high product, low product, then the operands
        lda 4,s
        ldb 7,s
        mul
        addd 1,s
        std 1,s
        bcc 1f
        inc ,s
1:      lda 5,s
        ldb 6,s
        mul
        addd 1,s
        std 1,s
        bcc 2f
        inc ,s
2:      puls d
        tfr d,x
        puls d
        leas 4,s
        rts
    "),
    // Signed: each negative operand counts the other one 65536 times too often.
    ("__smul32", "
        pshs d,x
        lbsr __umul32
        pshs d
        tfr x,d
        tst 2,s
        bpl 1f
        subd 4,s
1:      tst 4,s
        bpl 2f
        subd 2,s
2:      tfr d,x
        puls d
        leas 4,s
        rts
    "),
    // X:D by the 32 bits on the stack (low word first) -> X:D. The remainder replaces
    // the divisor on the stack.
    ("__udiv32", "
        pshs d
        pshs x
        ldd #0
        pshs d
        pshs d
        lda #32
        pshs a          ; count, remainder, dividend, return, divisor low, high
1:      asl 8,s
        rol 7,s
        rol 6,s
        rol 5,s
        ldd 3,s
        rolb
        rola
        std 3,s
        ldd 1,s
        rolb
        rola
        std 1,s
        bcs 2f
        cmpd 13,s
        blo 3f
        bhi 2f
        ldd 3,s
        cmpd 11,s
        blo 3f
2:      ldd 3,s
        subd 11,s
        std 3,s
        ldd 1,s
        sbcb 14,s
        sbca 13,s
        std 1,s
        inc 8,s
3:      dec ,s
        bne 1b
        ldd 1,s
        std 13,s
        ldd 3,s
        std 11,s
        leas 5,s
        puls x
        puls d,pc
    "),
    ("__urem32", "
        pshs d,x
        ldx 8,s
        ldd 6,s
        pshs d,x
        ldd 4,s
        ldx 6,s
        lbsr __udiv32
        puls d,x
        leas 4,s
        rts
    "),
    // Quotient toward zero, remainder with the sign of the dividend.
    ("__sdiv32", "
        pshs d,x
        pshs d,x
        ldx 12,s
        ldd 10,s
        pshs d,x        ; divisor, dividend, dividend as it was
        tfr s,x
        lbsr __abs32
        leax 4,s
        lbsr __abs32
        ldd 4,s
        ldx 6,s
        lbsr __udiv32
        pshs d,x
        lda 14,s
        eora 20,s
        bpl 1f
        tfr s,x
        lbsr __neg32
1:      puls d,x
        leas 12,s
        rts
    "),
    ("__srem32", "
        pshs d,x
        pshs d,x
        ldx 12,s
        ldd 10,s
        pshs d,x
        tfr s,x
        lbsr __abs32
        leax 4,s
        lbsr __abs32
        ldd 4,s
        ldx 6,s
        lbsr __udiv32
        tst 10,s
        bpl 1f
        tfr s,x
        lbsr __neg32
1:      puls d,x
        leas 8,s
        rts
    "),
    // The low word and high word at X.
    ("__abs32", "
        tst 2,x
        bpl 1f
        lbsr __neg32
1:      rts
    "),
    ("__neg32", "
        ldd #0
        subd ,x
        std ,x
        ldd #0
        sbcb 3,x
        sbca 2,x
        std 2,x
        rts
    "),
    // An index is outside: says so, with the address of the call.
    ("range.", "
        puls d
        subd #1
        leas -30,s
        leau ,s
        pshs d
        leax idx.,pcr
1:      lda ,x+
        beq 2f
        sta ,u+
        bra 1b
2:      lda ,s
        bsr 3f
        lda 1,s
        bsr 3f
        clr ,u
        leas 2,s
        leax ,s
        jsr panic.
3:      pshs a
        lsra
        lsra
        lsra
        lsra
        bsr 4f
        puls a
        anda #15
4:      adda #$90
        daa
        adca #$40
        daa
        sta ,u+
        rts
idx.:   fcb 105,110,100,101,120,32,111,117,116,32,111,102,32,114,97,110,103,101,32,97,116,32,36,0
    "),
];
/// Routines that work like functions: see `Base::Help`.
pub const WIDE: &[&str] = &["__umul32", "__smul32", "__udiv32", "__urem32", "__sdiv32", "__srem32", "panic.", "range."];
