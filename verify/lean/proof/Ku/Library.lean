import Ku.Base
/-! # What the parts of the library promise that are written with `unsafe`

All that is written without `unsafe` goes through the machine and the rules like any other program: nothing is promised for it.
Here is one `Promise` for each function that has `unsafe` in it, or that is one (`library-ja.md` says how each was looked at).

A promise has two sides. `pre` is what the caller has to see to; an ordinary file cannot be asked for anything, so a
function with something there has to be an `unsafe fn` (`#guard` at the end). The rest is what the caller may rely on, and
no more: which numbers may be others afterwards, and what the result can be. `Promise.run` is a step of the machine that
does the worst that a promise allows, so a proof about programs holds for whatever keeps it. -/
namespace Ku.Base
/-- What the caller has to see to. -/
inductive Pre
  /-- the memory of this argument is used by nobody else as long as the arena is -/
  | alone (i : Nat)
  /-- there is a 0 behind what this pointer leads to -/
  | zero (i : Nat)
  /-- this pointer leads to so many bytes, or to what this other argument says -/
  | bytes (i : Nat)
  /-- what was made by this argument is still there: its memory was not given back -/
  | there (i : Nat)
  /-- the result is not used after its memory is given back; no rule looks after it, as it is no `Shared` -/
  | goes
  /-- the arena outlives the mark -/
  | outlives (i : Nat)
  /-- the numbers are those of a call of the system that `Sys` has -/
  | call
  deriving Repr, DecidableEq
/-- What a result can be. -/
inductive Out
  | nothing
  /-- it does not come back -/
  | never
  | num (lo hi : Int)
  | tup (l : List Out)
  /-- one of these variants -/
  | alt (l : List (Nat × Out))
  /-- an own struct with these numbers in it -/
  | own (k : Nat) (l : List Out)
  /-- a slice of a part of what this argument leads to -/
  | part (i : Nat)
  /-- a text that is always there -/
  | text
  /-- bytes that nobody else has -/
  | fresh (w : Bool)
  /-- a pointer: a number, for all but `unsafe` -/
  | ptr
  /-- a mark of the arena that the first argument leads to -/
  | mark (t : Nat)
structure Promise where
  name : String
  sig : String
  bare : Bool := false
  pre : List Pre := []
  /-- the numbers that these arguments lead to may be any afterwards; nothing else changes that others can see -/
  writes : List Nat := []
  /-- variables of its own file that change, which no other file can see or look at -/
  own : List String := []
  /-- the rules know it by its name: what an arena is named by -/
  prim : Prim := .no
  out : Out := .nothing
  /-- it may stop the program -/
  stops : Bool := false

/-! ## The worst that it may do -/
/-- What a slice shows is any, the rest of the array stays. -/
def anyIn (l : List Val) (from_ n : Nat) : List Val := l.mapIdx fun i v => if from_ ≤ i ∧ i < from_ + n then v.spoilt else v
/-- The numbers there get other values. That is not a write to the whole of it, by which an arena would begin anew. -/
def St.stir (st : St) (a : At) (v : Val) : Got St := do
  let b ← st.obj a.o
  .ok { st with objs := st.objs.set a.o { b with val := ← b.val.set a.way v, log := (a.way, st.now + 1) :: b.log }, now := st.now + 1 }
def St.fill (st : St) (a : Val) : Got St := match a with
  | .ref o w true s _ false => do
    let v ← st.read { o, way := w }
    let v := match s, v with | some (i, n), .tup l => .tup (anyIn l i n) | some (i, n), .list l k => .list (anyIn l i n) k | _, v => v.spoilt
    st.stir { o, way := w } v
  | _ => .bad .shape
def fills (args : List Val) : List Nat → St → Got St
  | [], st => .ok st
  | i :: r, st => match args[i]? with | some a => do fills args r (← st.fill a) | _ => .bad .shape
mutual
def Out.make (args : List Val) : Out → St → Got (Val × St)
  | .nothing, st => .ok (.int 0, st)
  | .never, _ => .stop
  | .num lo hi, st => let (c, st) := st.coin; .ok (.int (lo + c % (hi - lo + 1)), st)
  | .ptr, st => .ok (.junk, st)
  | .tup l, st => do let (l, st) ← Out.makes args l st; .ok (.tup l, st)
  | .own k l, st => do let (l, st) ← Out.makes args l st; .ok (.own k l, st)
  | .alt l, st => do let (c, st) := st.coin; Out.pick args l (c % l.length) st
  | .part i, st => match args[i]? with
    | some (.ref o w _ (some (from_, n)) born node) =>
      let (x, st) := st.coin; let (y, st) := st.coin
      let x := x % (n + 1); .ok (.ref o w false (some (from_ + x, y % (n - x + 1))) born node, st)
    | some (.ref o w _ .none born node) => do
      let v ← st.read { o, way := w }
      let n ← count v
      let (y, st) := st.coin
      .ok (.ref o w false (some (0, y % (n + 1))) born node, st)
    | _ => .bad .shape
  | .text, st => let (n, st) := st.coin; .ok (.ref st.objs.length [] false (some (0, n)) st.now false, { st with objs := st.objs ++ [{ val := .tup (List.replicate n .junk) }] })
  | .fresh w, st => let (n, st) := st.coin; .ok (.ref st.objs.length [] w (some (0, n)) st.now false, { st with objs := st.objs ++ [{ val := .tup (List.replicate n .junk) }] })
  | .mark t, st => match args with | .ref a _ _ _ _ _ :: _ => .ok (.mark t a st.objs.length, st) | _ => .bad .shape
def Out.makes (args : List Val) : List Out → St → Got (List Val × St)
  | [], st => .ok ([], st)
  | o :: r, st => do let (v, st) ← o.make args st; let (l, st) ← Out.makes args r st; .ok (v :: l, st)
def Out.pick (args : List Val) : List (Nat × Out) → Nat → St → Got (Val × St)
  | [], _, _ => .stop
  | (t, o) :: _, 0, st => do match ← o.make args st with | (.tup l, st) => .ok (.alt t l, st) | (v, st) => .ok (.alt t [v], st)
  | _ :: r, k+1, st => Out.pick args r k st
end
def Promise.run (p : Promise) (args : List Val) (st : St) : Got (Val × St) := do p.out.make args (← fills args p.writes st)

/-! ## What that does not do

Nothing else changes: no object goes, none becomes another kind, and what was not lent to be written is as it was. So it
is enough to look at each function on its own to see that it keeps its promise. -/
theorem write_only {st st' : St} {a : At} {v : Val} (h : st.stir a v = .ok st') :
    (∀ o : Nat, o ≠ a.o → st'.objs[o]? = st.objs[o]?) ∧ (∀ o : Nat, (st'.objs[o]?).map (fun b : Obj => (b.live, b.arena)) = (st.objs[o]?).map fun b : Obj => (b.live, b.arena)) := by
  unfold St.stir St.obj at h
  cases e : st.objs[a.o]? with
  | none => simp [e, bind, Got.bind] at h
  | some b =>
    by_cases l : b.live = true
    · simp only [e, l, ite_true, bind, Got.bind] at h
      cases r : b.val.set a.way v with
      | ok w =>
        simp only [r, Got.ok.injEq] at h
        subst h
        refine ⟨fun o n => ?_, fun o => ?_⟩
        · simp [List.getElem?_set, Ne.symm n]
        · by_cases n : a.o = o
          · subst n
            have := (List.getElem?_eq_some_iff.1 e).1
            have q : st.objs[a.o] = b := Option.some.inj ((List.getElem?_eq_getElem this).symm.trans e)
            simp [List.getElem?_set, this, q, l]
          · simp [List.getElem?_set, n]
      | bad w => simp [r] at h
      | stop => simp [r] at h
    · simp [e, l, bind, Got.bind] at h
/-- The object that an argument leads to. -/
def Val.to? : Val → Option Nat | .ref o _ _ _ _ _ => some o | _ => .none
theorem fill_only {st st' : St} {a : Val} (h : st.fill a = .ok st') :
    (∀ o : Nat, a.to? ≠ some o → st'.objs[o]? = st.objs[o]?) ∧ (∀ o : Nat, (st'.objs[o]?).map (fun b : Obj => (b.live, b.arena)) = (st.objs[o]?).map fun b : Obj => (b.live, b.arena)) := by
  unfold St.fill at h
  split at h
  · rename_i o w s _
    cases r : st.read { o := o, way := w } with
    | ok v =>
      simp only [r, bind, Got.bind] at h
      have := write_only h
      exact ⟨fun p n => this.1 p fun e => n (by simp [Val.to?, e]), this.2⟩
    | bad => simp [r, bind, Got.bind] at h
    | stop => simp [r, bind, Got.bind] at h
  · cases h
/-- **Only what was lent to be written changes, and only its value.** -/
theorem fills_only {args : List Val} {l : List Nat} {st st' : St} (h : fills args l st = .ok st') :
    (∀ o : Nat, (∀ i ∈ l, ∀ a, args[i]? = some a → a.to? ≠ some o) → st'.objs[o]? = st.objs[o]?) ∧
    (∀ o : Nat, (st'.objs[o]?).map (fun b : Obj => (b.live, b.arena)) = (st.objs[o]?).map fun b : Obj => (b.live, b.arena)) := by
  induction l generalizing st with
  | nil => cases h; exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | cons i r ih =>
    unfold fills at h
    split at h
    · rename_i a e
      cases f : st.fill a with
      | ok s1 =>
        simp only [f, bind, Got.bind] at h
        have h1 := fill_only f
        have h2 := ih h
        exact ⟨fun o n => (h2.1 o fun j m => n j (.tail _ m)).trans (h1.1 o (n i (.head _) a e)), fun o => (h2.2 o).trans (h1.2 o)⟩
      | bad => simp [f, bind, Got.bind] at h
      | stop => simp [f, bind, Got.bind] at h
    · cases h

/-! ## The promises -/
/-- Those that have `unsafe` in them, or are one. Made from the source by `library.py`, which stops when the source has
another one, or another way to call one; the rest was written by hand. -/
def promises : List Promise := [
  { name := "arena.new", sig := "pub unsafe fn new(room: []mut u8) -> Arena", bare := true, pre := [.alone 0], out := .tup [.num 0 65535, .num 0 65535] },
  { name := "arena.bytes", sig := "pub unsafe fn bytes(a: &mut Arena, n: usize) -> []mut u8 from static", bare := true, pre := [.goes], out := .fresh true, stops := true },
  { name := "arena.text", sig := "pub unsafe fn text(a: &mut Arena, s: []u8) -> []u8 from static", bare := true, pre := [.goes], out := .fresh false, stops := true },
  { name := "arena.mark", sig := "pub unsafe fn mark(a: &mut Arena) -> Mark", bare := true, pre := [.outlives 0], out := .mark 0 },
  { name := "arena.back", sig := "pub fn back(m: Mark)", prim := .back },
  { name := "arena.kept", sig := "pub unsafe fn kept(a: &mut Arena) -> Kept", bare := true, pre := [.outlives 0], out := .mark 1 },
  { name := "arena.forget", sig := "pub fn forget(k: Kept)", prim := .back },
  { name := "mem.bytes", sig := "fn bytes(to: *u8, from: *u8, n: usize)", pre := [.bytes 0, .bytes 1] },
  { name := "names.new", sig := "pub unsafe fn new(heads: []mut Option<*Name>, room: arena.Arena) -> Names", bare := true, pre := [.alone 0], out := .tup [.ptr, .tup [.num 0 65535, .num 0 65535]] },
  { name := "names.look", sig := "fn look(first: Option<*Name>, s: []u8) -> Option<*Name>", pre := [.there 0], out := .ptr },
  { name := "names.find", sig := "pub unsafe fn find(t: &Names, s: []u8) -> Option<*Name>", bare := true, pre := [.there 0, .goes], out := .ptr },
  { name := "names.put", sig := "pub unsafe fn put(t: &mut Names, s: []u8) -> Option<*Name>", bare := true, pre := [.there 0, .goes], out := .ptr },
  { name := "str.from", sig := "pub unsafe fn from(p: *u8) -> []u8", bare := true, pre := [.zero 0], out := .fresh false },
  { name := "con.write", sig := "pub fn write(s: []u8)" },
  { name := "con.putc", sig := "pub fn putc(c: u8)" },
  { name := "con.getc", sig := "pub fn getc() -> Option<u8>", out := .alt [(0, .nothing), (1, .num 0 255)] },
  { name := "os.sys", sig := "pub unsafe extern fn sys(call: u16, a: usize, b: usize, c: usize) -> Result<usize, u8>", bare := true, pre := [.call], out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "os.named", sig := "fn named(call: u16, name: []u8, b: usize, c: usize) -> Result<usize, u8>", pre := [.call], out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "os.read", sig := "pub fn read(f: &File, to: []mut u8) -> Result<usize, u8>", writes := [1], out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "os.write", sig := "pub fn write(f: &File, from: []u8) -> Result<usize, u8>", out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "os.lseek", sig := "pub fn lseek(f: &File, at: i32, base: u16) -> Result<u32, u8>", out := .alt [(0, .num 0 4294967295), (1, .num 0 255)] },
  { name := "os.dup", sig := "pub fn dup(f: &File) -> Result<File, u8>", out := .alt [(0, .own 0 [.num 0 255]), (1, .num 0 255)] },
  { name := "os.dup2", sig := "pub fn dup2(f: &File, to: &File) -> Result<usize, u8>", out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "os.close", sig := "pub fn close(f: File) -> Result<usize, u8>", out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "os.memory", sig := "pub fn memory(keep: usize) -> []mut u8", out := .fresh true },
  { name := "os.ticks", sig := "pub fn ticks() -> u32", out := .num 0 4294967295 },
  { name := "os.getpid", sig := "pub fn getpid() -> u16", out := .num 0 65535 },
  { name := "os.execv", sig := "pub fn execv(name: []u8, args: [][]u8) -> Result<usize, u8>", out := .alt [(0, .num 0 65535), (1, .num 0 255)], stops := true },
  { name := "os.exit", sig := "pub fn exit(code: u8) -> !", out := .never, stops := true },
  { name := "proc.close", sig := "fn close(fd: u16)" },
  { name := "proc.begin", sig := "fn begin(args: [][]u8, listens: bool, tells: bool) -> Result<Child, u8>", out := .alt [(0, .own 0 [.num 0 65535, .num 0 255, .num 0 255]), (1, .num 0 255)], stops := true },
  { name := "proc.read", sig := "pub fn read(c: &Child, to: []mut u8) -> Result<usize, u8>", writes := [1], out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "proc.tell", sig := "pub fn tell(c: &Child, s: []u8)" },
  { name := "proc.wait", sig := "pub fn wait(c: Child) -> End", out := .tup [.num 0 255, .num 0 127] },
  { name := "proc.stops", sig := "pub fn stops(yes: bool)" },
  { name := "tty.start", sig := "pub fn start() -> Result<usize, u8>", own := ["first", "ours"], out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "tty.raw", sig := "pub fn raw()" },
  { name := "tty.normal", sig := "pub fn normal()" },
  { name := "tty.take", sig := "pub fn take()", own := ["theirs"] },
  { name := "tty.give", sig := "pub fn give()" },
  { name := "tty.read", sig := "pub fn read(to: []mut u8) -> Result<usize, u8>", writes := [0], out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "tty.write", sig := "pub fn write(s: []u8)" },
  { name := "multicomp.con.putc", sig := "pub fn putc(c: u8)" },
  { name := "multicomp.con.getc", sig := "pub fn getc() -> Option<u8>", out := .alt [(0, .nothing), (1, .num 0 255)] }]

/-- No `unsafe` is in these. But what `new` puts a node into comes from here, and only an arena knows whose it is. -/
def rooms : List Promise := [
  { name := "arena.take", sig := "pub fn take(a: &mut Arena, n: usize) -> *u8", prim := .room 0, out := .ptr, stops := true },
  { name := "arena.keep", sig := "pub fn keep(a: &mut Arena, n: usize) -> *u8", prim := .room 1, out := .ptr, stops := true }]
/-- These have no `unsafe` either, but hand an address to one of the three below, and what happens there the compiler does
not see. With those as `unsafe fn` these would have it, and stand above. -/
def through : List Promise := [
  { name := "mem.copy", sig := "pub fn copy(to: []mut u8, from: []u8)", writes := [0] },
  { name := "mem.move", sig := "pub fn move(all: []mut u8, to: usize, from: usize, n: usize)", writes := [0], stops := true },
  { name := "os.open", sig := "pub fn open(name: []u8, how: u16) -> Result<File, u8>", out := .alt [(0, .own 0 [.num 0 255]), (1, .num 0 255)] },
  { name := "os.unlink", sig := "pub fn unlink(name: []u8) -> Result<usize, u8>", out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "os.rename", sig := "pub fn rename(from: []u8, to: []u8) -> Result<usize, u8>", out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "os.chmod", sig := "pub fn chmod(name: []u8, mode: u16) -> Result<usize, u8>", out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "os.stat", sig := "pub fn stat(name: []u8, s: &mut Stat) -> Result<usize, u8>", writes := [1], out := .alt [(0, .num 0 65535), (1, .num 0 255)] },
  { name := "os.kind", sig := "fn kind(name: []u8) -> u16", out := .num 0 65535 },
  { name := "os.mkdir", sig := "pub fn mkdir(name: []u8, mode: u16) -> Result<usize, u8>", out := .alt [(0, .num 0 65535), (1, .num 0 255)] }]
/-- They ask something of who calls them, but only their own file can: a promise of that file. As an `unsafe fn` it would be
seen where they are called. -/
def hidden : List String := ["mem.bytes", "names.look", "os.named"]
/-- **Who may be called by an ordinary file asks nothing of it.** -/
def fair (p : Promise) : Bool := p.pre.isEmpty || p.bare || hidden.contains p.name
#guard (promises ++ rooms ++ through).all fair
#guard (promises ++ rooms ++ through).all fun p => !p.bare || !p.pre.isEmpty
#guard (promises.map (·.name)).eraseDups.length = promises.length
/-- `str.from` as it was in v0.2.0: any file could call it. -/
example : (promises.filter (·.name = "str.from")).all (fun p => !fair { p with bare := false }) = true := by decide
/-! ## What the system does with memory, by the number of a call -/
inductive Use
  | num
  /-- an address: a text up to a 0 -/
  | name
  /-- an address: so many bytes there are read, written, or both -/
  | reads (n : Nat) | writes (n : Nat) | both (n : Nat)
  /-- the same with as many as another value of the call says -/
  | readsBy (i : Nat) | writesBy (i : Nat)
  /-- addresses of texts, and a 0 -/
  | names
  deriving Repr, DecidableEq
structure Sys where
  call : Nat
  name : String
  uses : List Use
def system : List Sys := [
  ⟨0, "exit", [.num]⟩, ⟨1, "open", [.name, .num, .num]⟩, ⟨2, "close", [.num]⟩, ⟨3, "rename", [.name, .name]⟩, ⟨6, "unlink", [.name]⟩,
  ⟨7, "read", [.num, .writesBy 2, .num]⟩, ⟨8, "write", [.num, .readsBy 2, .num]⟩, ⟨9, "lseek", [.num, .both 4, .num]⟩,
  ⟨13, "chmod", [.name, .num]⟩, ⟨15, "stat", [.name, .writes 34]⟩, ⟨17, "dup", [.num]⟩, ⟨18, "getpid", []⟩,
  ⟨23, "execve", [.name, .names, .names]⟩, ⟨29, "ioctl 1", [.num, .num, .writes 20]⟩, ⟨29, "ioctl 3", [.num, .num, .reads 20]⟩,
  ⟨30, "brk", [.num]⟩, ⟨31, "sbrk", [.num]⟩, ⟨32, "fork", [.num]⟩, ⟨35, "signal", [.num, .num]⟩, ⟨36, "dup2", [.num, .num]⟩,
  ⟨40, "pipe", [.writes 4]⟩, ⟨42, "times", [.writes 20]⟩, ⟨51, "mkdir", [.name, .num]⟩, ⟨55, "waitpid", [.num, .writes 2, .num]⟩]
#print axioms fills_only
end Ku.Base
