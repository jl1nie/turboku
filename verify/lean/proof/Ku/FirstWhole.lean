import Ku.FirstFits

/-! # A program of the scope that the judge takes does not break, where G's part is given

`sitesFit` is what is computed beside `accepts`: that each event that is reached has what its site asks for. `GivenByG` is what is left: what is called, what comes
back, and what is let go of. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

def siteOk (p : Loaded) (C : Cert) (k i : Nat) : Bool :=
  (isTag (mev p C k i).what || wayOk p C k i) && (plainControl (mev p C k i).what || siteFit p C k i == some true)

/-- Every event that is reached has what its site asks for. -/
def sitesFit (p : Loaded) (C : Cert) : Bool := (functionScope p).all fun k => (List.range (fn p k).evs.size).all fun i =>
  !((fc C k).facts.getD i none).isSome || siteOk p C k i

section
variable (p : Loaded) (C : Cert) (G : Calls)

/-- **What is left to show**: calls, and letting go of what has an owner. -/
structure GivenByG : Prop where
  /-- cleaning up nothing does nothing, by what was chosen for it -/
  quiet : Quiet (B p C G)
  /-- what is so from the first event on speaks of the names of others only -/
  env : ∀ {k f g ρ ρ'}, (pr p C).funs[k]? = some f → (∀ x, x ∉ f.mine → ρ'.lookup x = ρ.lookup x) → G.entry k g ρ → G.entry k g ρ'
  /-- `also` speaks of calls and of cleaning up, not of where an event goes on -/
  same : ∀ {r r' : Rest}, (∀ t s, (∀ k i ρ, t ≠ .ev k i ρ) → r t s = r' t s) → G.also r → G.also r'
  runs : ∀ n, G.also (Base.run (pr p C) n)
  /-- `main` can begin -/
  start : ∀ orc, G.other.Pre (.call (main p) [] []) { objs := (pr p C).globs.map fun v => { val := v }, orc := orc }
  callStep : (B p C G).KeepsCall (pr p C)
  cleanStep : (B p C G).KeepsClean (pr p C)
  near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ
  clean : CleanOk p C G
  carry : CarryOk p C G
  calls : CallOk p C G
  rets : RetOk p C G
  drops : DropOk p C G
end

section
variable {p : Loaded} {C : Cert} {G : Calls}

theorem site_ok (f : sitesFit p C = true) {k i : Nat} (r : Reached p C k i) : siteOk p C k i = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp f k r.fun_) i (List.mem_range.mpr r.lt)
  rw [r.known] at h; simpa using h

theorem way_of (f : sitesFit p C = true) : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true := fun k i r no => by
  have h := site_ok f r
  simp only [siteOk,Bool.and_eq_true,Bool.or_eq_true] at h
  refine h.1.resolve_left fun e => ?_
  revert e no; generalize (mev p C k i).what = d; intro no e
  cases d <;> first | (cases e; done) | exact no _ rfl

theorem fit_of (f : sitesFit p C = true) {k i : Nat} (r : Reached p C k i) (c : plainControl (mev p C k i).what = false) : siteFit p C k i = some true := by
  have h := site_ok f r
  simp only [siteOk,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  exact h.2.resolve_left (by rw [c]; simp)

/-- An event for which nothing is computed is not there. -/
theorem no_sites (f : sitesFit p C = true) (a : accepts p C = true) {m : Theorems.Name} {Site : Rest → Nat → Nat → Env → St → Call → W → Type}
    (none_ : ∀ k i, Theorems.Do.name (mev p C k i).what = m → plainControl (mev p C k i).what = false ∧ siteFit p C k i = none) :
    EventSites (B p C G) (pr p C) m Site := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨c,e⟩ := none_ k i hn
  rw [fit_of f h.r c] at e; cases e

theorem control_sites' (a : accepts p C = true) (clean : CleanOk p C G) (f : sitesFit p C = true) : ControlSites (B p C G) (pr p C) := by
  intro rest ih also k i ρ st g m hk hm hc live ent names
  have h : Here p C G rest k i ρ st g := ⟨ih,also,reached a hk live,live,ent,names⟩
  have hn := what_ev a hk hm
  have c : plainControl (mev p C k i).what = true := by
    subst hn; cases hw : (mev p C k i).what <;> rw [hw] at hc <;> first | rfl | cases hc
  have nt : ∀ q, (mev p C k i).what ≠ .tag q := fun q hq => by rw [hq] at c; cases c
  have nb : noBegin (mev p C k i).what = true := by revert c; generalize (mev p C k i).what = e; cases e <;> intro c <;> first | rfl | cases c
  exact ⟨_,⟨{
    toSiteOn := h.on a (way_of f k i h.r nt) nb
    control := c
    matching := rfl
    ok := by have := after_ok a h.r; rwa [control_after c] at this
    clean := clean rest ih also k i ρ st g _ h.r ent }⟩⟩

theorem whole_contracts (a : accepts p C = true) (f : sitesFit p C = true) (l : GivenByG p C G) : FLocalContracts (B p C G) (pr p C) := by
  have way := way_of f
  have one : ∀ {k i}, Reached p C k i → ∀ {d}, (mev p C k i).what = d → plainControl d = false → siteFit p C k i = some true := fun r _ e c => fit_of f r (by rw [e]; exact c)
  exact {
    steady := steady a l.env l.quiet l.same
    runs := l.runs
    sites := control_sites' a l.clean f
    there := there a
    callStep := l.callStep
    cleanStep := l.cleanStep
    begin_ := begin_sites a l.quiet way fun k i r x v e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h
    def_ := def_sites a l.clean l.env l.near way fun k i r x how ps e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h
    put := put_sites a l.carry l.near l.quiet way fun k i r q x e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h
    swap := no_sites f a fun k i hn => by revert hn; generalize e : (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨rfl,by simp only [siteFit,e]⟩
    fill := no_sites f a fun k i hn => by revert hn; generalize e : (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨rfl,by simp only [siteFit,e]⟩
    look := see_sites a l.clean l.near way fun k i r q deep e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h
    aim := aim_sites a l.clean way fun k i r q e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h
    tag := tag_sites a l.quiet fun k i r q e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h
    change := change_sites a l.clean
      (change_hits l.near fun k i r q n e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq,Bool.and_eq_true] at h; exact h.2)
      way fun k i r q n e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq,Bool.and_eq_true] at h; exact h.1
    check := check_sites a l.clean way fun k i r x n le sure e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h
    size := size_sites a l.clean way fun k i r x n e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h
    open_ := open_sites a l.clean l.env l.near way fun k i r q names apart e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h
    call := call_sites a l.clean l.calls l.env l.near way fun k i r x who args e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h
    drop := drop_sites a l.clean l.drops way fun k i r x e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h
    ends := end_sites a l.clean l.near way fun k i r en => by
      revert en; generalize e : (mev p C k i).what = d; intro en
      cases d <;> first | (cases en; done) | (have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h)
    ret := ret_sites a l.rets fun k i r x e => by have h := one r e rfl; simp only [siteFit,e,Option.some.injEq] at h; exact h }

end

/-- **A program of the scope that the judge takes, and whose events have what their sites ask for, does not break**, whatever numbers nobody knows turn out to be,
and for every number of steps: what is called, what comes back and what is let go of is given by G. -/
theorem whole_right {p : Loaded} {C : Cert} (takes : accepts p C = true) (fits : sitesFit p C = true) {G : Calls} (given : GivenByG p C G) : Right (pr p C) (main p) :=
  f_scoped_right (whole_contracts takes fits given) given.start

#print axioms whole_right

end Ku.First
