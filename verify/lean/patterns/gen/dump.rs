use ku::project;
#[test]
fn dump() {
    let t = std::fs::read_to_string(std::env::var("PROBE").unwrap()).unwrap();
    let cases: Vec<(&str, &str)> = t.split("### ").skip(1).map(|c| c.split_once('\n').unwrap()).collect();
    std::panic::set_hook(Box::new(|_| {}));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let all = std::sync::Mutex::new(vec![String::new(); cases.len()]);
    std::thread::scope(|s| { for _ in 0..4 { s.spawn(|| while let Some((i, (n, t))) = { let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed); cases.get(i).map(|c| (i, c)) } {
        let f = project::target("fuzix").unwrap();
        let (r, d) = ku::dumped(|| std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| ku::modules::load("main.ku", t, &ku::modules::Places { dirs: vec![], target: f.files, ..Default::default() }).and_then(|m| ku::check(&m)).map(|_| ()).map_err(|e| format!("{}: {}", e.line, e.msg)))).unwrap_or(Err("CRASH".into())));
        all.lock().unwrap()[i] = format!("### {n}\n{}\n{d}", match r { Ok(_) => "=".to_string(), Err(e) => format!("! {}", e.replace('\n', " | ")) })
    }); } });
    std::fs::write(std::env::var("DUMP").unwrap(), all.into_inner().unwrap().concat()).unwrap()
}
