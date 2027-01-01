import Linea.Core.Mixed.OfferCodeSite
import Linea.Core.Mixed.SemanticRowLayer

/-! A loaded declaration determines the body tested at every depth.
The same action works with any producer level and any continuous
target family small at the receiver level. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain GraphBase
variable {d : Nat} {ds : Library d} {B : Receiver d} {w : Val d} {v : Val (d+B.arity)}

theorem method_laws (ok : admit ds = true) (hb : Block.codata B ∈ ds)
    (codes : DataCodes ds w) (prior : Prior (types ds) w B.key.level) (fit : Fits w B.params v)
    {m : Method d B.index.isSome (depth B.arity B.index.isSome)} {j : D}
    (hm : m ∈ B.methods) (hj : valid B.index v j) :
    OfferLaws (catalog ds) B v m.result (ext B.index v j) := by
  refine method_laws_of_layer ?_ ok hb codes prior fit hm hj
  intro k l e Γ R site
  exact ⟨fun hc hX => site.smallCode hc hX,
    fun hc hp hX hP meet x => site.meetCode hc hX hp hP meet x,
    fun hi hS hc hX hg hx => site.actCode hi hS hc hX hg hx⟩

theorem offers_laws (ok : admit ds = true) (hb : Block.codata B ∈ ds)
    (codes : DataCodes ds w) (prior : Prior (types ds) w B.key.level) (fit : Fits w B.params v) :
    Cuts.Laws B.level (valid B.index v) (offers (catalog ds) B v) :=
  offers_laws_of_methods fun _ hm _ hj => method_laws ok hb codes prior fit hm hj

end Linea.Core.Mixed.Real
