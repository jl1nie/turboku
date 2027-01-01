import Ku.Base
/-! # The step of the machine at an event, in pieces with names

The same as `Base.step` (`step_ev`): only its inner `let`s have names here, so that something can be proven of each. -/
namespace Ku.Base
def goE (rest : Rest) (k : Nat) (ρ : Env) (e : Ev) (st : St) (i : Nat) : Got (Val × St) := match e.to[i]? with | some t => rest (.ev k t ρ) st | _ => .stop
def onE (rest : Rest) (k : Nat) (e : Ev) (st : St) (ρ : Env) : Got (Val × St) := do
      match e.by_, e.what with
      | .when l all c, _ =>
        let yes := l.all fun (x, y) => match st.var ρ x with | .ok (.int m) => (m != 0) == y | .ok .none | .bad _ | .stop => false | _ => y
        if yes then if all then goE rest k ρ e st 0 else match c with
          | .any => let (c, st) := st.coin; goE rest k ρ e st (c % 2)
          | c => do let (n, st) ← c.eval st ρ; goE rest k ρ e st (if n = 0 then 1 else 0)
        else goE rest k ρ e st 1
      | .tag l, .tag p => do
        let (a, st) ← st.find ρ st.asked p
        match ← st.read a with
        | .alt t _ => goE rest k ρ e st ((l.findIdx? (·.contains t)).getD l.length)
        | .none => .bad .empty
        | _ => .bad .shape
      | _, _ => if e.to.length = 0 then .stop else if e.to.length = 1 then goE rest k ρ e st 0 else let (c, st) := st.coin; goE rest k ρ e st (c % e.to.length)
def doneE (rest : Rest) (k : Nat) (e : Ev) (st : St) (ρ : Env) : Got (Val × St) := do onE rest k e (← rest (.vars e.gone ρ) st).2 ρ
def openE (p : Place) (a : At) : St × Env → Nat × Part → Got (St × Env) := fun (st, ρ) (x, q) => do let (v, st) ← q.make st ρ (some (p, a)); set st ρ x v
def apartE (st : St) (a : At) : Got St := do match (← st.read a) with
        | .own _ l => (l.foldl St.loses st).write a .none
        | .mark .. => st.write a .none
        | _ => .ok st
def argE (own : Nat → Bool) (ρ : Env) : List Val × St → Nat → Got (List Val × St) := fun (l, st) x => do let (v, st) ← st.hand ρ x (own x); .ok (l ++ [v], st)
def whoE (st : St) (ρ : Env) : Who → Got (Nat × List (Nat × Nat))
        | .fn j => .ok (j, [])
        | .val x => do match ← st.var ρ x with | .code j vars => .ok (j, vars) | .none => .bad .empty | _ => .bad .shape
def knownE (st : St) (p : Place) : Option (Place × At) := match st.asked with | some (q, a) => if q = p then some (q, a) else .none | _ => .none
def evE (pr : Prog) (rest : Rest) (n k : Nat) (e : Ev) (ρ : Env) (st : St) : Got (Val × St) :=
    let done := doneE rest k e; let on := onE rest k e
    match e.what with
    | .join | .either | .head | .out | .point => done st ρ
    | .begin_ x v => let (st, ρ) := new st ρ x v; done st ρ
    | .def_ x how l => do
      let (l, st) ← makes st ρ l
      let (st, ρ) ← set st ρ x (← built st ρ how l)
      done st ρ
    | .put p x => do
      let (v, st) ← st.hand ρ x (pr.solo k x)
      st.kept pr ρ k p
      let (_, st) ← rest (.vars e.gone ρ) st
      let (a, st) ← st.place ρ p true
      let was := match st.read a with | .ok w => w | _ => .none
      on (← (st.loses was).writeAnew e.anew a v) ρ
    | .fill p x => do
      let (v, st) ← st.hand ρ x (pr.solo k x)
      let (a, st) ← st.place ρ p
      done (← st.write a v) ρ
    | .swap old p x => do
      let (v, st) ← st.hand ρ x (pr.solo k x)
      let (a, st) ← st.place ρ p
      let was ← st.read a
      if was.isNone then .bad .empty
      let (st, ρ) ← set (← st.writeAnew e.anew a v) ρ old was
      done st ρ
    | .look p deep => do
      let (a, st) ← st.place ρ p
      let v ← st.read a
      if deep then st.whole n [v]
      done (if deep then st.sees a v else st.saw a) ρ
    | .aim p => do let (a, st) ← st.place ρ p; let _ ← st.read a; done st ρ
    | .tag p => do let (a, st) ← st.place ρ p; let _ ← st.read a; done { st with asked := some (p, a) } ρ
    | .change p n => do
      let (k, st) ← n.eval st ρ
      let (a, st) ← st.place ρ p
      match ← st.read a with
      | .list l _ =>
        let k : Int := match n with | .any => k % (l.length + 1) | _ => k
        if 0 ≤ k ∧ k ≤ l.length then done (← st.write a (.list l k.toNat)) ρ else .stop
      | .none => .bad .empty
      | _ => .bad .shape
    | .open_ p names apart => do
      let known := knownE st p
      let (a, st) ← st.find ρ known p
      St.right pr ρ k p a
      let (st, ρ) ← names.foldlM (openE p a) (st, ρ)
      let st ← if pr.spent k p names apart then st.spend a else if apart then apartE st a else .ok st
      done st ρ
    | .check a n le sure => do
      let (a, st) ← a.eval st ρ; let (n, st) ← n.eval st ρ
      if 0 ≤ a ∧ a + (if le then 0 else 1) ≤ n then done st ρ else if sure && !st.small then .bad .outside else .stop
    | .size x n => do
      let (n, st) ← n.eval st ρ
      match ← st.var ρ x with
      | .ref o w wr (some (i, k)) born node => if 0 ≤ n ∧ n ≤ k then do done (← st.write { o := ← ρ.obj x } (.ref o w wr (some (i, n.toNat)) born node)) ρ else if st.small then done st ρ else .stop
      | .none => .bad .empty
      | _ => .bad .shape
    | .call r f args => do
      let (l, st) ← args.foldlM (argE (pr.solo k) ρ) (([] : List Val), st)
      let (j, vars) ← whoE st ρ f
      let (v, st) ← rest (.call j l vars) st
      let (st, ρ) ← set st ρ r v
      done st ρ
    | .drop x => do done (← rest (.vars [(x, true)] ρ) st).2 ρ
    | .end_ l | .turn l | .fail l => do let (_, st) ← rest (.vars e.gone ρ) st; on (ρ.ends st l) ρ
    | .ret x => do
      let (v, st) ← match x with | some x => st.hand ρ x (pr.solo k x) | _ => .ok (.int 0, st)
      let (_, st) ← rest (.vars e.gone ρ) st
      .ok (v, ρ.ends st ((pr.funs[k]?).elim [] (·.mine)))
private theorem ok_of_bind {m : Got α} {f : α → Got β} (h : m.bind f = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | ok a => exact ⟨a, rfl, h⟩
  | bad _ => cases h
  | stop => cases h
/-- No arena begins again, or what is written is a whole: then it is a write like any other. -/
theorem writeAnew_no {st : St} {a : At} {v : Val} : st.writeAnew false a v = st.write a v := by
  unfold St.writeAnew; cases st.write a v <;> rfl
/-- What is written as a whole lets go of the nodes by itself. -/
theorem writeAnew_whole {st : St} {a : At} {v : Val} (root : a.way = []) : st.writeAnew b a v = st.write a v := by
  cases b with
  | false => exact writeAnew_no
  | true =>
    cases h : st.write a v with
    | bad => simp only [St.writeAnew, h]; rfl
    | stop => simp only [St.writeAnew, h]; rfl
    | ok s =>
      simp only [St.writeAnew, h]
      change Got.ok _ = _
      unfold St.write at h
      obtain ⟨c, _, h⟩ := ok_of_bind h; obtain ⟨u, _, h⟩ := ok_of_bind h; cases h
      simp only [root, List.isEmpty_nil, ite_true, St.kill, Got.ok.injEq, St.mk.injEq, and_true]
      refine List.ext_getElem? fun i => ?_
      simp only [List.getElem?_mapIdx, List.getElem?_map]
      generalize (st.objs.set a.o _)[i]? = b
      cases b with
      | none => rfl
      | some b => by_cases hb : b.arena.any (· / 256 == a.o) = true <;> simp [hb]
/-- One that begins again: the write, and then its nodes are gone. -/
theorem writeAnew_ok {st s : St} {a : At} {v : Val} (h : st.writeAnew b a v = .ok s) :
    ∃ s', st.write a v = .ok s' ∧ (s = s' ∨ s = s'.kill fun _ b => b.arena.any (· / 256 == a.o)) := by
  obtain ⟨s', h1, h⟩ := ok_of_bind h
  refine ⟨s', h1, ?_⟩
  split at h <;> cases h <;> simp
theorem step_ev {pr : Prog} {rest : Rest} (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e) : step pr rest n (.ev k i ρ) st = evE pr rest n k e ρ st := by
  simp only [step, hf, he, Option.bind]
  obtain ⟨what, gone, to, by_⟩ := e
  cases what with
  | open_ p names apart =>
    show Got.bind _ _ = Got.bind _ _
    refine congrArg _ (funext fun (a, s1) => ?_)
    refine congrArg _ (funext fun _ => ?_)
    refine congrArg _ (funext fun (s2, ρ2) => ?_)
    by_cases hs : pr.spent k p names apart = true
    · simp only [hs, ite_true]; rfl
    · simp only [hs]
      cases apart with
      | false => rfl
      | true =>
        show Got.bind _ _ = Got.bind (Got.bind _ _) _
        cases s2.read a with
        | ok v => cases v <;> rfl
        | _ => rfl
  | call r f args =>
    show Got.bind _ _ = Got.bind _ _
    refine congrArg _ (funext fun (l, s1) => ?_)
    cases f with
    | fn j => rfl
    | val x =>
      show Got.bind _ _ = Got.bind (Got.bind _ _) _
      cases s1.var ρ x with
      | ok v => cases v <;> rfl
      | _ => rfl
  | ret x =>
    simp only [evE, hf]
    cases x <;> rfl
  | _ => rfl
end Ku.Base
