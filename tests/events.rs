//! What the rules of safety saw: the row of events, what is dropped, and what everybody looks at. Once the ku version has
//! the same rules, both have to say the same here (tests/rules, examples, self).
use ku::modules::{Places, load};

const SOURCE: &str = "own struct O { v: []mut u8 } drop fin
fn fin(o: O) { let O(v) = o
 v[0] = 9 }
fn main() { var a: [4]u8
 let o = O(&mut a[1..])
 var n: u8 = 0
 while n < 2 { o.v[n] = n
  n += 1 }
}
";
#[test]
fn the_form_stays() {
    let m = load("main.ku", SOURCE, &Places { target: ku::project::target("fuzix").unwrap().files, ..Default::default() }).unwrap();
    let (r, t) = ku::shown(&m);
    r.unwrap();
    let at = t.find("== fin").unwrap();
    let got: String = t[at..].lines().take_while(|l| !l.starts_with("== ") || l.contains("fin") || l.contains("main")).map(|l| format!("{l}\n")).collect();
    if std::env::var("KU_WRITE").is_ok() {
        std::fs::write("tests/common/events.txt", &got).unwrap()
    }
    assert_eq!(got, std::fs::read_to_string("tests/common/events.txt").unwrap(), "{got}")
}
