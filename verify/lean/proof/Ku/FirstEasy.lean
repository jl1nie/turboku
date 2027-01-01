import Ku.FirstWays

/-! # `aim`, `look`, `check`, `size` and `tag` of an accepted program

Each of them is `…Fit`, which is computed, and a theorem that it gives the site. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

section
variable (p : Loaded) (C : Cert)

/-- The event leaves the judge with `w`, and what it cleans up behind it is as good. -/
def leaves (k i : Nat) (w : W) : Bool :=
  decide (Ok (cx p C k) w) && decide (Ok (cx p C k) ((cleanJ (mev p C k i).gone (cx p C k)) w).2)

def fits (k i : Nat) (q : Place) : Bool := !(fact C k i).old && placeFit (cx p C k) (fact C k i) (bound C k i) q

def aimFit (k i : Nat) (q : Place) : Bool := fits p C k i q && leaves p C k i (aimJ q (cx p C k) (start C k i)).2

def lookFit (k i : Nat) (q : Place) (deep : Bool) : Bool := fits p C k i q &&
  if deep then (match tyOf (cx p C k) q with | some (t,false) => !views p.D t | _ => false) && leaves p C k i ((deepLookJ q (cx p C k)) (start C k i)).2
  else leaves p C k i ((Ku.Judge.there q false (cx p C k)) (start C k i)).2

def checkFit (k i : Nat) (a n : NumE) (le sure : Bool) : Bool :=
  let c := cx p C k; let f := fact C k i; let w := start C k i
  !f.old && numFit c f (bound C k i) a && numFit c f (bound C k i) n && lensFit c f.nums && decide (Ok c (num a c w).2) && decide (Ok c (checkRead c w a n)) &&
  (!sure || Num.inside f.nums a n le) && leaves p C k i ((checkThen a n le sure (pure ()) c) w).2

def sizeFit (k i : Nat) (x : Nat) (n : NumE) : Bool :=
  let c := cx p C k; let f := fact C k i; let w := start C k i
  !f.old && (match c.f.types.getD x .void with | .slice .. => true | _ => false) && !arenaTy c.D (c.f.types.getD x .void) && c.f.mine.getD x true &&
  numFit c f (bound C k i) n && lensFit c f.nums && f.nums.span.any (fun q => q.1 == .len x && decide (q.2.2 ≤ 65535)) &&
  decide (Ok c (sizeMid c w n)) && decide (Ok c (usable x c (sizeMid c w n)).2) && leaves p C k i (sizeW c w x n)

def tagFit (k i : Nat) (q : Place) : Bool :=
  let c := cx p C k
  fits p C k i q && (match tyOf c q with | some (.enum ..,false) => true | _ => false) && (match Shape.place (S p) k q with | some (.enum ..,false,_) => true | _ => false) && !(after p C k i).ends &&
  (match (mev p C k i).by_ with | .tag _ => true | _ => false) && (mev p C k i).gone.isEmpty && decide (Ok c ((Ku.Judge.there q false c) (start C k i)).2)
end

section
variable {p : Loaded} {C : Cert} {G : Calls}

/-- What is at hand where an event begins. -/
structure Here (p : Loaded) (C : Cert) (G : Calls) (rest : Rest) (k i : Nat) (ρ : Env) (st : St) (g : Call) : Prop where
  ih : (B p C G).inv.does rest
  also : G.also rest
  r : Reached p C k i
  live : LiveMaskedCore (B p C G).M.S ((B p C G).M.cx k) g k ρ st ((B p C G).M.F k i) ((B p C G).M.pending k i) ((B p C G).M.dead k i)
  ent : G.entry k g ρ
  names : (B p C G).Names k i ρ st

section
variable {rest : Rest} {k i : Nat} {ρ : Env} {st : St} {g : Call}

theorem Here.core (h : Here p C G rest k i ρ st g) : AtCore (cx p C k) g ρ st (fact C k i) := h.live.1
theorem Here.lives (h : Here p C G rest k i ρ st g) : Live (S p) g k ρ st (dead C k i) := h.live.2.1
theorem Here.bound (h : Here p C G rest k i ρ st g) : ∀ x ∈ bound C k i, ∃ o, ρ.lookup x = some o := h.names.bound

theorem Here.place (h : Here p C G rest k i ρ st g) {q : Place} (f : fits p C k i q = true) :
    FindReady (cx p C k) g ρ st (start C k i).f q ∧ ∃ t d, tyOf (cx p C k) q = some (t,d) ∧ ReadType (cx p C k) g ρ q t d := by
  simp only [fits,Bool.and_eq_true,Bool.not_eq_true'] at f
  exact ⟨find_ready f.1,place_fit h.core h.bound f.2⟩

theorem leaves_ok {w : W} (h : leaves p C k i w = true) : Ok (cx p C k) w ∧ Ok (cx p C k) ((cleanJ (mev p C k i).gone (cx p C k)) w).2 := by
  simpa only [leaves,Bool.and_eq_true,decide_eq_true_eq] using h
end

/-- The sites of one name, from those of its events. -/
theorem sites_of (a : accepts p C = true) {m : Theorems.Name} {Site : Rest → Nat → Nat → Env → St → Call → W → Type}
    (s : ∀ rest k i ρ st g, Here p C G rest k i ρ st g → Theorems.Do.name (mev p C k i).what = m → ∃ w, Nonempty (Site rest k i ρ st g w)) :
    EventSites (B p C G) (pr p C) m Site := by
  intro rest ih also k i ρ st g hk hm live ent names
  exact s rest k i ρ st g ⟨ih,also,reached a hk live,live,ent,names⟩ (what_ev a hk hm)

/-- Everything that is not of the event itself. -/
def Here.on {rest : Rest} {k i : Nat} {ρ : Env} {st : St} {g : Call} (a : accepts p C = true) (h : Here p C G rest k i ρ st g)
    (way : wayOk p C k i = true) (nb : noBegin (mev p C k i).what = true := by simp [*,noBegin]) : SiteOn (B p C G) (pr p C) k i ρ (at_ C k i) where
  toSiteStep := siteStep a h.r
  dead := dead_edges' a h.r nb
  guard := way_guard way ρ
  selected := way_selected way ρ

/-- What the judge has cleaned up behind an event is cleaned up as it says: this is G's. -/
def CleanOk (p : Loaded) (C : Cert) (G : Calls) : Prop := ∀ rest, (B p C G).inv.does rest → G.also rest → ∀ k i ρ st g w, Reached p C k i → G.entry k g ρ →
    CoreCleanRule (S p) (cx p C k) k rest g ρ st w (mev p C k i).gone (dead C k i)

theorem aim_sites (a : accepts p C = true) (clean : CleanOk p C G) (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → ∀ q, (mev p C k i).what = .aim q → aimFit p C k i q = true) :
    EventSites (B p C G) (pr p C) .aim (AimSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨q,hw⟩ : ∃ q, (mev p C k i).what = .aim q := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,rfl⟩
  have f := fit k i h.r q hw
  simp only [aimFit,Bool.and_eq_true] at f
  obtain ⟨ready,t,d,_,ty⟩ := h.place f.1
  have l := leaves_ok f.2
  exact ⟨_,⟨{ toSiteOn := h.on a (way k i h.r (by simp [hw])), p := q, t, b := d, hw, hj := hw, ty, ready, ok := l.1, okClean := l.2
              clean := fun s => clean rest h.ih h.also k i ρ s g _ h.r h.ent }⟩⟩

theorem look_site (a : accepts p C = true) (clean : CleanOk p C G) {rest : Rest} {k i : Nat} {ρ : Env} {st : St} {g : Call} (h : Here p C G rest k i ρ st g) (way : wayOk p C k i = true)
    {q : Place} {deep : Bool} (hw : (mev p C k i).what = .look q deep) (f : lookFit p C k i q deep = true) : Nonempty (LookSite (B p C G) (pr p C) rest k i ρ st g (at_ C k i)) := by
  simp only [lookFit,Bool.and_eq_true] at f
  obtain ⟨ready,t,d,e,ty⟩ := h.place f.1
  cases deep with
  | false =>
    have l := leaves_ok (by simpa using f.2)
    exact ⟨.lookShallow { toSiteOn := h.on a way, p := q, t, b := d, hw, hj := hw, ty, hP := ready, ok := l.1, okClean := l.2
                          clean := fun s s' => clean rest h.ih h.also k i ρ _ g _ h.r h.ent }⟩
  | true =>
    have f2 := f.2
    simp only [ite_true,Bool.and_eq_true,e] at f2
    cases d with
    | true => cases f2.1
    | false =>
      have l := leaves_ok f2.2
      have nv : views g.S.D t = false := by rw [h.core.typ.D]; exact (Bool.not_eq_true' _).mp f2.1
      exact ⟨.lookDeep { toSiteOn := h.on a way, p := q, t, b := false, hw, hj := hw, ty, hP := ready, ok := l.1, okClean := l.2
                         ready := deep_rule_noview_core (w := start C k i) h.core ready ty nv l.1
                         clean := fun s s' v => clean rest h.ih h.also k i ρ _ g _ h.r h.ent }⟩

theorem look_sites (a : accepts p C = true) (clean : CleanOk p C G) (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → ∀ q d, (mev p C k i).what = .look q d → lookFit p C k i q d = true) :
    EventSites (B p C G) (pr p C) .look (LookSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨q,deep,hw⟩ : ∃ q deep, (mev p C k i).what = .look q deep := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,_,rfl⟩
  have f := fit k i h.r q deep hw
  exact ⟨_,look_site a clean h (way k i h.r (by simp [hw])) hw f⟩

theorem check_sites (a : accepts p C = true) (clean : CleanOk p C G) (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → ∀ x n le sure, (mev p C k i).what = .check x n le sure → checkFit p C k i x n le sure = true) :
    EventSites (B p C G) (pr p C) .check (CheckSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨x,n,le,sure,hw⟩ : ∃ x n le sure, (mev p C k i).what = .check x n le sure := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,_,_,_,rfl⟩
  have f := fit k i h.r x n le sure hw
  simp only [checkFit,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,Bool.or_eq_true] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨old,fa⟩,fn⟩,lens⟩,okA⟩,okN⟩,sure'⟩,l⟩ := f
  have l := leaves_ok l
  have ha := num_fit h.core h.bound x fa
  have hn := num_fit h.core h.bound n fn
  have same : (checkRead (cx p C k) (start C k i) x n).f.nums = (fact C k i).nums :=
    (num_less okN).rest.2.2.2.2.1.trans (num_less okA).rest.2.2.2.2.1
  obtain ⟨ν,hν,hh,hc⟩ := counts_of h.core lens
  have hh' : Num.Holds (checkRead (cx p C k) (start C k i) x n).f.nums ν := by rw [same]; exact hh
  have inside : sure = true → Num.inside (checkRead (cx p C k) (start C k i) x n).f.nums x n le = true := by
    intro e; rw [same]; subst e; simpa using sure'
  exact ⟨_,⟨{ toSiteOn := h.on a (way k i h.r (by simp [hw])), a := x, n, le, sure, ν, hw, hjNode := hw
              pa := num_ready_all old x, pn := num_ready_all old n
              num := { value := hν, counts := hc, holds := hh'
                       enabled := rfl, tyA := ha.1, tyN := hn.1, okA := okA, okN := okN, fineA := ha.2, fineN := hn.2
                       omitted := inside }
              okClean := l.2
              clean := fun s => clean rest h.ih h.also k i ρ s g _ h.r h.ent }⟩⟩

theorem size_sites (a : accepts p C = true) (clean : CleanOk p C G) (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → ∀ x n, (mev p C k i).what = .size x n → sizeFit p C k i x n = true) :
    EventSites (B p C G) (pr p C) .size (SizeSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨x,n,hw⟩ : ∃ x n, (mev p C k i).what = .size x n := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,_,rfl⟩
  have f := fit k i h.r x n hw
  simp only [sizeFit,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨old,ty⟩,noA⟩,mine⟩,fn⟩,lens⟩,full⟩,okN⟩,okU⟩,l⟩ := f
  have l := leaves_ok l
  have slice : ∃ t m, (cx p C k).f.types.getD x .void = .slice t m := by
    revert ty; generalize (cx p C k).f.types.getD x .void = u; cases u <;> intro ty <;> first | exact ⟨_,_,rfl⟩ | cases ty
  have hn := num_fit h.core h.bound n fn
  have same : (sizeMid (cx p C k) (start C k i) n).f.nums = (fact C k i).nums := (num_less okN).rest.2.2.2.2.1
  exact ⟨_,⟨{ toSiteOn := h.on a (way k i h.r (by simp [hw])), x, n, hw, hj := hw, hP := num_ready_all old n
              rules := { ty := slice
                         numTy := hn.1, fine := hn.2, enabled := rfl, numOk := okN, usableOk := okU
                         counts := by
                           obtain ⟨ν,hν,hh,hc⟩ := counts_of h.core lens
                           have hh' : Num.Holds (sizeMid (cx p C k) (start C k i) n).f.nums ν := by rw [same]; exact hh
                           exact ⟨ν,hν,hh',hc⟩
                         lenRange := by
                           intro o way wr i' k' born node hv
                           obtain ⟨ν,hν,hh⟩ := h.core.cov.nums
                           obtain ⟨q,hq,h3⟩ := List.any_eq_true.mp full
                           simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h3
                           have h1 := hν.2 x o way wr i' k' born node hv
                           have h2 := (hh.1 q hq).2
                           rw [h3.1,h1] at h2
                           omega
                         arena := fun o ho => h.lives.no_arena ho (by rw [(h.core.typ.vars x o ho).1,h.core.typ.D]; exact noA)
                         mine := (h.core.typ.mine x).trans mine }
              okClean := l.2
              clean := fun s => clean rest h.ih h.also k i ρ s g _ h.r h.ent }⟩⟩

theorem tag_sites (a : accepts p C = true) (q : Quiet (B p C G)) (fit : ∀ k i, Reached p C k i → ∀ q, (mev p C k i).what = .tag q → tagFit p C k i q = true) :
    EventSites (B p C G) (pr p C) .tag (TagSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨pl,hw⟩ : ∃ pl, (mev p C k i).what = .tag pl := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,rfl⟩
  have f := fit k i h.r pl hw
  simp only [tagFit,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.isEmpty_iff] at f
  obtain ⟨⟨⟨⟨⟨⟨f1,ty'⟩,shape⟩,ends⟩,by_⟩,gone⟩,ok⟩ := f
  obtain ⟨ready,t,d,e,ty⟩ := h.place f1
  rw [e] at ty'
  obtain ⟨z,hz,enum⟩ : ∃ z, Shape.place (S p) k pl = some z ∧ ∃ i ts m, z = (.enum i ts,false,m) := by
    revert shape
    generalize Shape.place (S p) k pl = z
    intro shape
    cases z with
    | none => cases shape
    | some z =>
      obtain ⟨t,b,m⟩ := z
      cases b with
      | true => cases t <;> cases shape
      | false => cases t <;> first | (cases shape; done) | exact ⟨_,rfl,_,_,_,rfl⟩
  cases hb : (mev p C k i).by_ <;> rw [hb] at by_ <;> first | (cases by_; done) | skip
  rename_i ls
  cases d with
  | true => cases t <;> cases ty'
  | false =>
    cases t <;> first | (cases ty'; done) | skip
    exact ⟨_,⟨{ toSiteStep := siteStep a h.r, p := pl, j := _, ts := _, ls, q := z, hw, hb, hjNode := hw, hp := ready, ty, shape := hz, enum, ok, empty := gone
                restEmpty := fun ρ st => q.safe h.ih fun _ => rfl
                dead := dead_edges' a h.r (by simp [*,noBegin])
                selected := selected_tag_core hw hb rfl ends }⟩⟩

end
end Ku.First
