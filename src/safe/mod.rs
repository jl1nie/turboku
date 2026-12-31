//! What makes a program safe, one rule a function (docs/LANGUAGE.md 13, 26 and 28; the names are those of
//! the proofs). `types` answers by the type alone; `trace` is the only place that knows the tree.
//! No match here has a `_` that lets something pass: what is new in the tree has to be written here too.
#![deny(clippy::wildcard_enum_match_arm)]
pub(crate) mod calls;
mod lend;
mod life;
pub(crate) mod marks;
pub(crate) mod origin;
pub(crate) mod own;
pub(crate) mod shown;
pub(crate) mod trace;
pub(crate) mod types;
pub(crate) mod views;
mod who;

/// Every rule can be left out, one by one, to see whether the tests and the programs that are made by the thousand
/// notice (KU_WITHOUT=name; KU_WITHOUT=? lists them). Only on this branch.
pub(crate) fn without(rule: &str) -> bool {
    static OUT: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    debug_assert!(RULES.iter().any(|r| r.0 == rule), "{rule}");
    OUT.get_or_init(|| {
        let r = std::env::var("KU_WITHOUT").ok().filter(|r| !r.is_empty());
        if r.as_deref() == Some("?") {
            RULES.iter().for_each(|r| println!("{}\t{}\t{}", r.0, r.1, r.2));
            std::process::exit(0)
        }
        if let Some(r) = &r && !RULES.iter().any(|x| x.0 == r) {
            panic!("KU_WITHOUT={r}: there is no such rule")
        }
        r
    }).as_deref() == Some(rule)
}
/// The name, the file, and what the rule says.
pub const RULES: &[(&str, &str, &str)] = &[
    ("own-both-ways", "own.rs", "&& の片方だけで渡した物を断る"),
    ("own-join", "own.rs", "道が合う所で、片方で渡した物を「無い」とする"),
    ("own-conv", "own.rs", "道が合う所で、ほかの道に残った物を片付ける"),
    ("own-leaves", "own.rs", "ループを抜けた後の片付けをそろえる"),
    ("own-gone", "own.rs", "渡した後、値の無い時に使うのを断る"),
    ("own-twice", "own.rs", "同じ式の中で、使って渡すのを断る"),
    ("own-outside", "own.rs", "クロージャの中で外の物を渡すのを断る"),
    ("own-stays", "own.rs", "欄や要素や参照の先からは渡せない"),
    ("own-again", "own.rs", "次の回に、前の回と同じ物がある"),
    ("lend-hit", "lend.rs", "見ている間に、自分の見える所で替えるのを断る"),
    ("lend-read", "lend.rs", "書ける借りの間に、読むのを断る"),
    ("lend-given", "lend.rs", "関数の結果の先を、名前で替えるのを断る"),
    ("lend-also", "lend.rs", "名前の無い見方ごしにした事を、元にした事と数える"),
    ("lend-strays", "lend.rs", "どこか分からないenumの変化を、同じ型のグローバル全部と数える(規則E)"),
    ("lend-parts", "lend.rs", "違う欄は離れている(外すと、断りすぎる)"),
    ("life-stays", "life.rs", "グローバル、ノード、引数の先に、先に終わる物をしまえない"),
    ("life-outside", "life.rs", "クロージャの外の変数に、中や別の物の見方をしまえない"),
    ("life-ends", "life.rs", "終わる変数を、後で使う物が見ていない"),
    ("life-gives", "life.rs", "結果が、自分の変数を見ていない"),
    ("life-from", "life.rs", "結果が見る引数を、from が名指している"),
    ("from-args", "origin.rs", "呼び出しの結果が、引数の見る物を見る"),
    ("from-parts", "origin.rs", "入れ物の一部にしまった物を、入れ物が見る"),
    ("from-through", "origin.rs", "参照ごしに借りた物が、参照の先も見る"),
    ("from-read", "origin.rs", "読むだけの見方の奥は、読むだけ"),
    ("from-new", "origin.rs", "新しい値を入れた変数は、前に見ていた物を忘れる(外すと、断りすぎる)"),
    ("views-together", "views.rs", "1つのクロージャが、替える物と、それを見る物を一緒に使えない"),
    ("views-twice", "views.rs", "同じ関数がくれた書ける借りを、交互に使えない"),
    ("views-drop", "views.rs", "片付けが、見ている先を替える"),
    ("views-drop-calls", "views.rs", "片付ける関数がグローバルを替える"),
    ("views-loops", "views.rs", "ループの次の回に持ち越した物も見る"),
    ("marks-back", "marks.rs", "片付いた印の間の物を、後で使えない"),
    ("marks-passed", "marks.rs", "印を渡した呼び出しで終わる印"),
    ("marks-lent", "marks.rs", "&mut で貸した印は、替わったと見る"),
    ("marks-args", "marks.rs", "印と一緒に渡した物も、呼び先で使われる(規則E)"),
    ("marks-moves", "marks.rs", "印が別の変数に移ると、間の物もその名になる"),
    ("marks-same", "marks.rs", "印をもらって返す関数は、同じ印を返すかもしれない(規則F)"),
    ("marks-got", "marks.rs", "ノードから出した物も、いま得た物"),
    ("marks-within", "marks.rs", "ノードの中を見る物は、ノードと同じ古さ"),
    ("marks-filled", "marks.rs", "新しいノードは、入れた物とも同じ古さ"),
    ("who-value", "calls.rs", "fn の値がくれる物は、値になった関数の全部がくれる物(規則Aの2)"),
    ("does-value", "calls.rs", "fn の値を呼ぶと、値になった関数の全部がする事をする(規則Aの2)"),
    ("who-param", "calls.rs", "&fn の引数は、届くクロージャの全部(規則Aの3)"),
    ("does-calls", "calls.rs", "関数がする事に、呼び先の分を足す(規則B)"),
    ("site-closures", "calls.rs", "呼び出しがする事に、渡したクロージャの分を足す(規則C)"),
    ("gives-global", "calls.rs", "結果が見るグローバルを数える(規則D)"),
    ("after-over", "calls.rs", "呼び出しが替えた物を、後で使えない(規則E)"),
    ("after-args", "calls.rs", "呼び出しが替えた物を、一緒に渡せない(規則E)"),
    ("strays-calls", "calls.rs", "呼び先が、同じ型のenumを替える"),
    ("late", "calls.rs", "どのグローバルを見るかを、全体で決める"),
    ("marks-arena", "calls.rs", "別のアリーナの印とは関係ない(外すと、断りすぎる)"),
    ("marks-shown", "origin.rs", "関数がくれたスライスや参照も、いま得た物(規則D)"),
    ("marks-result", "origin.rs", "関数がくれたノードも、いま得た物(規則D)"),
];
