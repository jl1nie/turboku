//! How much stack a program uses from one of its checks to the next, worked out from its listing.
//! The stages (self/) ask in functions that call themselves whether there is still enough of it
//! (`mem.deep`, `mem.room` and others): who asks has the number of bytes that the second value of
//! `mem.start` says until somebody asks again. To ask is to compare something with `mem.stack`.
use std::collections::{BTreeMap, BTreeSet};

/// A line of a listing: a label, or an instruction and what stands behind it.
enum Line { Label(String), Op(String, String) }
/// The lines of each function. Labels inside of one have a number behind the last point (the
/// Rust version) or are an address (ku-list).
fn functions(text: &str) -> BTreeMap<String, Vec<Line>> {
    let mut all = BTreeMap::new();
    let mut name = String::new();
    for l in text.lines().filter(|l| !l.starts_with(';') && !l.trim().is_empty()) {
        let l = l.trim_end();
        let bare = if l.as_bytes().get(4) == Some(&b' ') && l[..4].bytes().all(|c| c.is_ascii_hexdigit()) { l[4..].trim_start() } else { l };
        if let Some(n) = bare.strip_suffix(':').filter(|n| !n.contains(' ')) {
            let inside = n.rsplit_once('.').is_some_and(|r| r.1.bytes().all(|c| c.is_ascii_digit())) || n.len() == 5 && n.starts_with('l') && n[1..].bytes().all(|c| c.is_ascii_hexdigit());
            if inside { all.entry(name.clone()).or_insert_with(Vec::new).push(Line::Label(n.into())) } else { name = n.into(); all.entry(name.clone()).or_insert_with(Vec::new); }
            continue;
        }
        // Both write the instruction from the same column on.
        let mut words = l.get(20..).unwrap_or("").split_whitespace();
        let Some(op) = words.next() else { continue };
        all.entry(name.clone()).or_insert_with(Vec::new).push(Line::Op(op.into(), words.next().unwrap_or("").into()));
    }
    all
}
/// What is on the stack somewhere in a function, and whether it has asked on every way there.
type State = (i32, bool);
/// What a function calls and where, the most it has on the stack itself before and after it asks (with
/// the address that a call puts there), and whether nobody comes back from it without that.
#[derive(Default, Clone, PartialEq)]
struct Uses { calls: Vec<(String, State)>, most: [i32; 2], sure: bool, values: bool }
fn uses(name: &str, lines: &[Line], sure: &dyn Fn(&str) -> bool, all: &dyn Fn(&str) -> bool, ends: &dyn Fn(&str) -> bool) -> Uses {
    let size = |r: &str| r.split(',').map(|r| if matches!(r, "a" | "b" | "cc" | "dp") { 1 } else { 2 }).sum::<i32>();
    let mut at: BTreeMap<String, State> = BTreeMap::new();
    fn meet(at: &mut BTreeMap<String, State>, n: &str, s: State) {
        at.entry(n.to_string()).and_modify(|o| *o = (o.0.max(s.0), o.1 && s.1)).or_insert(s);
    }
    loop {
        let before = at.clone();
        let mut u = Uses { sure: true, ..Uses::default() };
        // None where nobody gets to, as far as is known by now.
        let mut now: Option<State> = Some((0, false));
        let (mut table, mut here) = (String::new(), String::new());
        for l in lines {
            let (op, a) = match l {
                Line::Label(n) => {
                    if let Some(s) = now { meet(&mut at, n, s) }
                    now = at.get(n).copied();
                    here = n.clone();
                    continue;
                }
                Line::Op(op, a) => (op.as_str(), a.as_str()),
            };
            // The ways of a match lie in a table.
            if op == "fdb" {
                if let Some(s) = at.get(&format!("[{here}]")).copied() { for n in a.split(',') { meet(&mut at, n, s) } }
                continue;
            }
            let Some((d, asked)) = &mut now else { continue };
            let mut left = false;
            // As in `cmpu ,s++`, which takes from it what it compares with.
            *d += match a { ",--s" => 2, ",-s" => 1, ",s+" => -1, ",s++" => -2, _ => 0 };
            match op {
                "pshs" => *d += size(a),
                "puls" => {
                    left = a.contains("pc");
                    if left { u.sure &= *asked }
                    *d -= size(a)
                }
                "leas" => if let Some(n) = a.strip_suffix(",s").and_then(|n| n.parse::<i32>().ok()) { *d -= n },
                "ldx" => if let Some(n) = a.strip_prefix('#') { table = n.into() },
                "bsr" | "lbsr" | "jsr" => {
                    u.most[*asked as usize] = u.most[*asked as usize].max(*d + 2);
                    if a.contains([',', '[']) { u.values = true } else { u.calls.push((a.into(), (*d + 2, *asked))) }
                    *asked |= sure(a);
                    left = ends(a)
                }
                "rts" => { u.sure &= *asked; left = true }
                "jmp" if a.contains([',', '[']) => { meet(&mut at, &format!("[{table}]"), (*d, *asked)); left = true }
                "jmp" | "bra" | "lbra" | "tail" => {
                    if all(a) {
                        u.calls.push((a.into(), (*d, *asked)));
                        u.sure &= *asked || sure(a) || a == name
                    } else { meet(&mut at, a, (*d, *asked)) }
                    left = true
                }
                _ if op.starts_with("cmp") && a.trim_start_matches(['<', '>']) == "mem.stack" => *asked = true,
                _ if op.starts_with('b') && op.len() == 3 && op != "bit" || op.starts_with("lb") && op.len() == 4 => meet(&mut at, a, (*d, *asked)),
                _ => {}
            }
            u.most[*asked as usize] = u.most[*asked as usize].max(*d);
            if left { now = None }
        }
        if at == before { return u }
        // More with every round: it does not see that something in there never comes back.
        assert!(at.values().all(|s| s.0 < 10_000), "{name}: what is on the stack has no end");
    }
}
pub struct Found {
    /// Functions that come back to themselves and nobody asks on the way.
    pub rounds: Vec<Vec<String>>,
    /// The most from somebody who asks to the next one, and on which way.
    pub most: i32,
    pub way: String,
    /// How many ask whatever happens in them, and which call functions of functions that are values: where they lead is not looked at.
    pub asking: usize,
    pub values: Vec<String>,
}
/// `ends` are functions that do not come back, or after which nothing matters.
pub fn look(text: &str, ends: &BTreeSet<String>) -> Found {
    let lines = functions(text);
    // Who surely asks is known when nothing changes any more: at first it is nobody.
    let mut all: BTreeMap<&str, Uses> = BTreeMap::new();
    loop {
        let next = lines.iter().map(|(n, l)| (n.as_str(), uses(n, l, &|c| all.get(c).is_some_and(|u| u.sure), &|c| lines.contains_key(c), &|c| ends.contains(c)))).collect();
        if next == all { break }
        all = next
    }
    // Where one leads to with nobody asking on the way; who leads to itself is in a round.
    let to = |n: &str| all[n].calls.iter().filter(|c| !c.1.1 && all.contains_key(c.0.as_str()) && !ends.contains(&c.0));
    let mut leads: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for n in all.keys() {
        let (mut seen, mut open) = (BTreeSet::new(), vec![*n]);
        while let Some(k) = open.pop() {
            for (c, _) in to(k) { if seen.insert(c.as_str()) { open.push(c) } }
        }
        leads.insert(n, seen);
    }
    let mut rounds: Vec<Vec<String>> = vec![];
    for (n, l) in &leads {
        if !l.contains(n) || rounds.iter().flatten().any(|r| r == n) { continue }
        rounds.push(l.iter().filter(|k| leads[*k].contains(n)).map(|k| k.to_string()).collect())
    }
    // A jump back to the start with nothing on the stack is a loop.
    rounds.retain(|r| r.iter().any(|n| to(n).any(|(c, s)| s.0 > 0 && r.contains(c))));
    // The most that one has there until somebody asks, or behind the place where it asks itself.
    type Way = (i32, String);
    fn deep<'a>(n: &'a str, asked: bool, all: &BTreeMap<&'a str, Uses>, known: &mut BTreeMap<(&'a str, bool), Way>, skip: &dyn Fn(&str) -> bool) -> Way {
        if let Some(w) = known.get(&(n, asked)) { return w.clone() }
        known.insert((n, asked), (0, String::new()));
        let u = &all[n];
        let mut best = (u.most[asked as usize], n.to_string());
        for (c, (d, a)) in &u.calls {
            let Some((c, _)) = all.get_key_value(c.as_str()) else { continue };
            if *a != asked || skip(c) { continue }
            let (more, way) = deep(c, false, all, known, skip);
            if d + more > best.0 { best = (d + more, format!("{n} > {way}")) }
        }
        known.insert((n, asked), best.clone());
        best
    }
    // Only behind a function that comes back to itself can the stack be as deep as it may get when
    // somebody asks. The rest is as deep as it is.
    let calls = |n: &str| all[n].calls.iter().filter(|c| all.contains_key(c.0.as_str()) && !ends.contains(&c.0));
    let leads_to = |n: &str| {
        let (mut seen, mut open) = (BTreeSet::new(), vec![n.to_string()]);
        while let Some(k) = open.pop() { for (c, _) in calls(&k) { if seen.insert(c.clone()) { open.push(c.clone()) } } }
        seen
    };
    let reach: BTreeMap<&str, BTreeSet<String>> = all.keys().map(|n| (*n, leads_to(n))).collect();
    let turning: Vec<&&str> = all.keys().filter(|n| reach[**n].contains(**n) && calls(n).any(|(c, s)| s.0 > 0 && (c == **n || reach[c.as_str()].contains(**n)))).collect();
    let free: BTreeSet<&str> = turning.iter().flat_map(|n| reach[**n].iter().map(|s| s.as_str()).chain([**n])).collect();
    let round: BTreeSet<String> = rounds.iter().flatten().cloned().collect();
    let mut known = BTreeMap::new();
    let (most, way) = free.iter().map(|n| deep(n, true, &all, &mut known, &|c| ends.contains(c) || round.contains(c))).max_by_key(|w| w.0).unwrap_or_default();
    Found { rounds, most, way, asking: all.values().filter(|u| u.sure).count(), values: all.iter().filter(|u| u.1.values).map(|u| u.0.to_string()).collect() }
}
