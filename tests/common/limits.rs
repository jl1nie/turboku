//! Programs that are larger and larger in one way each, to see how much goes into the memory and
//! the stack of the stages (self/).
use crate::owned::PRE;
/// What it is, how many there may be at least with -O0 and -O1 and with -O2 (0: only who measures
/// asks for it), and what stands in the function.
pub struct Way { pub name: &'static str, pub least: [usize; 2], body: Box<dyn Fn(usize) -> String + Sync> }
const ITEMS: &str = "var a: [8]u16
var l: [4]u32
var q: [8]u8
fn id(x: u16) -> u16 { return x + a[1] }
fn lg(x: u32) -> u32 { return x + l[1] }
fn yes(x: u16) -> bool { return x > a[2] }
";
impl Way {
    pub fn program(&self, n: usize) -> String {
        let b = (self.body)(n);
        let b = if b.contains("match x") { format!("let x: Option<u16> = Some(a[1])\n{b}") } else { b };
        format!("use con\n{PRE}{ITEMS}\nfn f() -> u16 {{ {{ a[3] = 3\n{b} }}\n return log }}\nfn main() {{ con.putn(f()) }}\n")
    }
}
fn way(name: &'static str, least: [usize; 2], body: impl Fn(usize) -> String + Sync + 'static) -> Way { Way { name, least, body: Box::new(body) } }
fn all(n: usize, f: &dyn Fn(usize) -> String) -> String { (0..n).map(f).collect() }
fn within(n: usize, open: &str, last: &str, close: &str) -> String { format!("{}{last}{}", open.repeat(n), close.repeat(n)) }
fn sum(n: usize, f: &dyn Fn(usize) -> String) -> String { (0..n).map(f).collect::<Vec<_>>().join(" + ") }
fn own(n: usize) -> String { all(n, &|k| format!("let v{k} = open({})\n", k % 5)) }
pub fn ways() -> Vec<Way> {
    vec![
        way("values with owners in one expression", [54, 36], |n| own(n) + "let n = " + &sum(n, &|k| format!("count(v{k}, 1)")) + "\nnote(n)\n"),
        way("variables with owners", [66, 48], own),
        way("terms", [94, 65], |n| format!("a[0] = {}\nnote(a[0])\n", sum(n, &|k| format!("a[{}]", k % 8)))),
        way("calls in a sum", [92, 63], |n| format!("note({})\n", sum(n, &|k| format!("id({k})")))),
        way("long terms", [46, 46], |n| format!("l[0] = {}\nnote(l[0] as u16)\n", sum(n, &|k| format!("l[{}]", k % 4)))),
        way("parentheses", [23, 7], |n| format!("note({})\n", within(n, "a[1] - (", "1", ")"))),
        way("calls in calls", [11, 11], |n| format!("note({})\n", within(n, "id(", "1", ")"))),
        way("indexes in indexes", [24, 4], |n| format!("note({})\n", within(n, "a[", "1", " & 7]"))),
        way("conditions", [92, 60], |n| format!("if {} {{ note(1) }}\n", (0..n).map(|k| format!("id({k}) > a[2]")).collect::<Vec<_>>().join(" && "))),
        way("ifs in ifs", [32, 30], |n| within(n, "if a[3] > 2 { ", "note(1)", " }")),
        way("ifs behind else", [54, 29], |n| all(n, &|k| format!("if a[1] == {k} {{ note({k}) }} else ")) + "{ note(1) }"),
        way("loops in loops", [20, 9], |n| within(n, "while a[3] == 1 { ", "a[3] = 2", " }") + "\nnote(a[3])"),
        way("matches in matches", [19, 19], |n| all(n, &|k| format!("match x {{ None => {{}}, Some(m{k}) => {{ ")) + "note(1)" + &" } }".repeat(n)),
        way("ifs with assignments", [54, 54], |n| all(n, &|k| format!("if a[{}] > {k} {{ a[{}] = a[{}] + {k} }} else {{ a[{}] = {k} }}\n", k % 8, (k + 1) % 8, (k + 2) % 8, (k + 3) % 8)) + "note(a[0])\n"),
        way("statements", [113, 113], |n| all(n, &|k| format!("a[{}] = a[{}] + {k}\n", k % 8, (k + 1) % 8)) + "note(a[0])\n"),
        way("products in products", [0, 0], |n| format!("note({})\n", within(n, "(a[2] * ", "a[1]", ")"))),
        way("long differences in long differences", [0, 0], |n| format!("l[0] = {}\nnote(l[0] as u16)\n", within(n, "l[1] - (", "1", ")"))),
        way("calls with long numbers in calls", [0, 0], |n| format!("l[0] = {}\nnote(l[0] as u16)\n", within(n, "lg(", "1", ")"))),
        way("conditions with && and || in turn", [0, 0], |n| format!("if {}yes(1){} {{ note(1) }}\n", all(n, &|k| format!("(yes({k}) {} ", if k % 2 == 1 { "&&" } else { "||" })), ")".repeat(n))),
        way("! in !", [0, 0], |n| format!("if {} {{ note(1) }}\n", within(n, "!(yes(1) && ", "yes(2)", ")"))),
        way("other types in other types", [0, 0], |n| format!("note({})\n", within(n, "(a[1] as u8 as u16 + ", "1", ")"))),
        way("for in for", [0, 0], |n| all(n, &|k| format!("for i{k} in 0..1 {{ ")) + "note(1)" + &" }".repeat(n)),
        way("variables", [0, 0], |n| all(n, &|k| format!("var v{k} = a[{}]\nv{k} += {k}\n", k % 8)) + "note(" + &sum(n.clamp(1, 20), &|k| format!("v{k}")) + ")\n"),
        way("terms of one byte", [0, 0], |n| format!("q[0] = {}\nnote(u16(q[0]))\n", sum(n, &|k| format!("q[{}]", k % 8)))),
    ]
}
