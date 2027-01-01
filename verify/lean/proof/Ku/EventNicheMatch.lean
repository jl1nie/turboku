import Ku.Kept
import Ku.Lend
import Ku.Load
import Ku.NumLink
import Ku.EventBareMake
import Ku.Load
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover

/- The actual compiler form observed in if let Some(x)=option is
if (do { init x (cast option); x != 0 }) { yes } else { no }.
The machine should inspect the enum tag *before* introducing the
strictly typed x. Use the existing MatchE/Tag/Open mechanism instead
of allowing an integer 0 in Fits for a Shared or lent. -/

def nicheDestination : Ty → Bool
  | .ref _ | .lent _ false => true
  | _ => false

def nicheInit (D : Defs) (f : Fn) (cond : TE) : Option (Nat × Nat × TE) := do
  let .do_ [.init (.mk (.local x) ty) (.mk (.cast src) dest)] test := cond.k | none
  let .bin .ne (.mk (.local y) yt) (.mk (.int 0) zt) := test.k | none
  if x != y || !nicheDestination ty || !(same ty dest && same ty yt && same ty zt) then none else do
    let v ← f.vars[x]?
    if v.param || v.caught || !same v.ty ty || !Mean.TE.isPlace src || D.moves src.ty then none else do
      let tag ← D.niche src.ty
      let .enum i a := src.ty | none
      let [u] ← (D.variants i a)[tag]? | none
      if same u ty then some (x,tag,src) else none

mutual
partial def mentionsNicheB (x : Nat) (b : List TS) : Bool := b.any fun s =>
  let (es,bs) := Mean.TS.inside s
  (match s with
    | .end_ l => l.contains x
    | .decl v => x == v
    | .take _ binds => binds.any fun p => p.1 == x
    | .matchE _ arms _ _ => arms.any fun a => a.2.1.any (·.1 == x)
    | _ => false) || es.any (mentionsNicheE x) || bs.any (mentionsNicheB x)
partial def mentionsNicheE (x : Nat) (e : TE) : Bool :=
  (match e.k with | .local v => x == v | .do_ b _ => mentionsNicheB x b | _ => false) ||
  (Mean.TE.parts e).any (mentionsNicheE x)
end

/- Candidate normalization for statements only. It rejects cases where
the binding occurs on the false arm or after the if in the same block.
No changes to the existing Mean, Rust compiler or Judge. -/

mutual
partial def nicheBlock (D : Defs) (f : Fn) : List TS → List TS
  | [] => []
  | s::tail =>
    let recur := nicheBlock D f
    let s' := match s with
      | .if_ cond yes no =>
        match nicheInit D f cond with
        | some (x,tag,src) =>
          if mentionsNicheB x no || mentionsNicheB x tail then .if_ cond (recur yes) (recur no)
          else .matchE src [([Int.ofNat tag],[(x,0)],recur yes)] (recur no) false
        | none => .if_ cond (recur yes) (recur no)
      | .while_ c b => .while_ c (recur b)
      | .loop b stays => .loop (recur b) stays
      | .steps c first b after => .steps c first (recur b) (recur after)
      | .for_ v lo hi b => .for_ v lo hi (recur b)
      | .each p v over n b => .each p v over n (recur b)
      | .match_ e arms other full => .match_ e (arms.map fun (tags,b) => (tags,recur b)) (recur other) full
      | .matchE e arms other full => .matchE e (arms.map fun (tags,binds,b) => (tags,binds,recur b)) (recur other) full
      | _ => s
    s' :: recur tail
end

def nicheFn (D : Defs) (f : Fn) : Fn :=
  { f with
    body := nicheBlock D f f.body
    clos := f.clos.map fun cl => {cl with body := nicheBlock D f cl.body} }

def nicheEventsT (c : Mean.Cfg) (n : Nat) : Array Mean.Node × Array Ty :=
  Mean.eventsT (if c.asIs then c else {c with F := nicheFn c.D c.F}) n

def loadNicheCandidate (c : String) (mode : Nat) : Except String Loaded := do
  let l := c.splitOn "\n"
  let p ← Whole.read c
  let q := Base.Case.read c
  let has := (l.filter (·.startsWith "F ")).map fun x => (x.splitOn " ").getD 1 ""
  -- One that was refused early has no events there.
  let more := (p.last.map fun g => (List.range (g.clos.size + 1)).map fun n => s!"f{g.id}_{n}").flatten.filter (!has.contains ·)
  let ids := (has ++ more).toArray
  let code (f n : Nat) := (ids.findIdx? (· == s!"f{f}_{n}")).getD ids.size
  let mut fs : Array FunI := ((q.pr.funs.map fun (f : Base.Fun) => ({ name := "", evs := #[], types := #[], mine := #[], params := f.params, prim := f.prim } : FunI)) ++ more.map fun _ => default).toArray
  for g in p.last do for n in List.range (g.clos.size + 1) do
    let k := code g.id n
    let was := q.pr.funs.getD k { params := if n = 0 then List.range g.params else (g.clos.getD (n - 1) default).params, evs := [] }
    let (evs, types) := nicheEventsT { D := p.defs, F := g, code, first := mode == 1, asIs := mode == 0 } n
    let sig := p.defs.sigs.getD g.id default
    let mine := (Array.range types.size).map fun x => x ≥ g.vars.size || (g.vars.getD x default).level == n
    let caught := if n = 0 then [] else (g.clos.getD (n - 1) default).caught
    let gone := if mode == 0 then some ((was.evs.map (·.gone)).toArray) else none
    let f : FunI := { name := if n = 0 then sig.name else s!"{sig.name}.{n}", evs := evs, types := types, mine := mine, params := was.params, names := g.vars.map (fun v => v.name), prim := was.prim, sig := (if n = 0 then some sig else none), caught := caught, gone := gone, hidden := g.vars.map (fun v => v.kind != .named), ptrs := types.map fun t => !p.defs.some_ (fun | .slice .. | .lent .. | .clo .. => true | _ => false) Defs.deep t }
    fs := fs.setIfInBounds k f
  for (f, k) in p.defs.sigs.toList.zipIdx do
    fs := fs.modify (code k 0) fun g => if g.name == "" then { g with name := f.name, sig := some f, types := f.params.toArray } else g
  let globs := (q.pr.globs.map (ofVal q.pr.globs.length)).toArray
  return { name := l.headD "", said := l.getD 1 "", D := p.defs, fs, code := (code · 0), case := q, globs }

-- Only an actual niche enum read by value can trigger the candidate.

theorem niche_init_selected {D : Defs} {f : Fn} {cond : TE} {x tag : Nat} {src : TE}
    (h : nicheInit D f cond = some (x,tag,src)) :
    D.niche src.ty = some tag ∧ D.moves src.ty = false ∧ Mean.TE.isPlace src = true := by
  unfold nicheInit at h
  split at h
  · rename_i x0 ty src0 dest test e
    split at h
    · split at h
      · simp at h
      · simp only [bind,Option.bind_eq_some_iff] at h
        obtain ⟨v,hv,h⟩ := h
        split at h
        · simp at h
        · rename_i hc
          simp only [bind,Option.bind_eq_some_iff] at h
          obtain ⟨tag0,htag,h⟩ := h
          split at h
          · simp only [bind,Option.bind_eq_some_iff] at h
            obtain ⟨ts,hts,h⟩ := h
            split at h
            · split at h
              · cases h
                simp at hc
                exact ⟨htag,hc.2,hc.1.2⟩
              · simp at h
            · simp at h
          · simp at h
    · simp at h
  · simp at h

-- The value test in Base.onE on a positive branch recognizes a nonnull

-- reference, but the empty niche is encoded as integer zero. This

-- establishes exactly the branch equivalence used by the rewriting.

def nicheTruth : Val → Bool
  | .int n => n != 0
  | .none => false
  | _ => true

theorem niche_ref_true {S : World} {T : Objs} {v : Val} {t : Ty}
    (h : Fits S false T v t) (kind : nicheDestination t = true) :
    nicheTruth v = true := by
  cases h <;> simp [nicheDestination,nicheTruth] at *
  case int => cases t <;> simp_all [Ty.int]

theorem niche_active_branch {S : World} {T : Objs} {v : Val} {t : Ty}
    {st : St} {ρ : Env} {tag : Nat}
    (h : Fits S false T v t) (kind : nicheDestination t = true) :
    built st ρ (.bare tag) [.alt tag [v]] = .ok v ∧ nicheTruth v = true := by
  exact ⟨by simp [built],niche_ref_true h kind⟩

theorem niche_empty_branch {st : St} {ρ : Env} {tag other : Nat} :
    built st ρ (.bare tag) [.alt other []] = .ok (.int 0) ∧ nicheTruth (.int 0) = false := by
  exact ⟨rfl,rfl⟩

#print axioms niche_ref_true

#print axioms niche_active_branch

#print axioms niche_empty_branch

#print axioms niche_init_selected

end Ku.Event.Revised
