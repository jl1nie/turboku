import Ku.EventPastControl
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem at_nums_core {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {sn : Num.State}
    (h : AtCore c g ρ st f) (hn : ∃ ν, numOf ρ st ν ∧ Num.Holds sn ν) :
    AtCore c g ρ st {f with nums := sn} :=
  ⟨{h.cov with nums := hn},h.typ,h.tab,h.more⟩

end Ku.Event.Revised
