//! Large values that a function only reads: said, but not an error.
fn notes(src: &str) -> Vec<String> {
    let head = "struct S { a: u16, b: u16, c: u16 }\nown struct F { a: u16, b: u16, c: u16 } drop end\nfn end(f: F) { let F(_, _, _) = f }\nvar g: S\nvar p: Option<*S>\nvar t: u16\nfn add(s: &mut S) { s.a += 1 }\nfn see(s: &S) { t += s.a }\n";
    ku::front(&format!("{head}{src}\nfn main() {{ }}\n")).unwrap_or_else(|e| panic!("{e}\n{src}")).notes.into_iter().map(|n| n.msg).collect()
}
fn said(src: &str) -> bool {
    let n = notes(src);
    assert!(n.len() < 2, "{n:?}");
    n.len() == 1
}
#[test]
fn read_only_copies() {
    assert_eq!(notes("fn f(s: S) -> u16 { return s.a + s.c }"), ["each call copies the 6 bytes of 's', which is only read; 's: &S' lends it"]);
    for s in [
        "fn f(s: S) { see(&s) }",
        "fn f(s: S) { let S(a, _, _) = s\n t = a }",
        "fn f(s: S) { for i in 0..3 { t += s.b } }",
        "fn f(s: [8]u8) -> u8 { return s[2] }",
        "fn f(s: [8]u8) { for x in &s { t += u16(x.*) } }",
        "fn f(s: (u16, u16, u16)) -> u16 { return s.1 }",
        "fn f(s: Option<(u16, u16)>) { match s { Some(x) => t = x.0, None => t = 0 } }",
        "fn call(f: &fn()) { f() }\nfn f(s: S) { call(|| { t += s.a }) }",
    ] {
        assert!(said(s), "{s}")
    }
}
#[test]
fn copies_with_a_use() {
    for s in [
        // Small, lent already, owned, kept, given on, changed.
        "struct P { x: u16, y: u16 }\nfn f(s: P) -> u16 { return s.x }",
        "fn f(s: []u8) -> u8 { return s[0] }",
        "fn f(s: &S) -> u16 { return s.a }",
        "fn f(s: *S) -> u16 { return unsafe { s.a } }",
        "fn f(s: F) { let F(a, _, _) = s\n t = a }",
        "fn f(s: S) { g = s }",
        "fn f(s: S) -> S { return s }",
        "fn f(s: S) { let x = s\n see(&x) }",
        "fn f(mut s: S) { s.a += 1\n see(&s) }",
        "fn f(mut s: S) { s.b = 3\n see(&s) }",
        "fn f(mut s: S) { add(&mut s) }",
        "fn f(s: S) { let q = &s\n t = q.a }",
        "fn f(mut s: [8]u8) { s[t] = 1 }",
        "fn call(f: &fn()) { f() }\nfn f(mut s: S) { call(|| { s.a = 1 }) }",
    ] {
        assert!(!said(s), "{s}")
    }
}
