; A call of ku leaves its arguments where FUZIX looks for them: the number in D, the
; first value in X, the others behind the return address. FUZIX gives back an error
; number in D, or 0 there and the value in X.
sys:    swi
        cmpd #0
        beq 1f          ; B is 0: Ok(X)
        exg a,b
        tfr d,x         ; a byte is the high half of X
        ldb #1          ; Err(D)
1:      rts
; What the linker knows of the stack: see src/stack.rs.
need:   ldd #need.
        rts
floor:  addd #asks.
        std limit.
        rts
