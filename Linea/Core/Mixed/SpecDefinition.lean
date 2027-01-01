import Linea.Core.Instance
import Linea.Core.Mixed.Resources
import Linea.Core.Mixed.SpecSigLayout

/-! Symbolic checking for definitions resolved against a mixed layout.
`soundDef` transports a successful check through specialization, using
the generated types for inference and the unchanged groups for payment. -/
namespace Linea.Core.Mixed.Spec
open Scheme
variable {p d n : Nat} {fuel : Nat} {ds : Library d}

/-- Symbolic inference can omit the codomain sort in a lambda.
Regularity in the specialized context recovers that premise. -/
private theorem inferredType (ρ : Val p) {n} {Γ : Expr.Ctx p (d+n)} {t a : Expr p (d+n)}
    (g : Ready ds (n := n) (Expr.context ρ Γ))
    (h : Expr.inferWith (Expr.fits fuel) Γ t = some a) :
    Typed ds (n := n) (Expr.context ρ Γ) (t.atLevels ρ) (a.atLevels ρ) := by
  cases t with
  | var => rw [Expr.inferWith] at h; cases h; exact .var
  | univ => rw [Expr.inferWith] at h; cases h; exact .univ
  | pi q x y | lam q x y =>
    rw [Expr.inferWith] at h
    obtain ⟨z,hx,h⟩ := Option.bind_eq_some_iff.mp h
    cases z <;> try contradiction
    obtain ⟨w,hy,h⟩ := Option.bind_eq_some_iff.mp h
    have dom := inferredType ρ g hx
    rw [Expr.atLevels] at dom
    have v := g.push dom
    rw [← Expr.at_push] at v
    have body := inferredType ρ (n := n+1) v hy
    rw [Expr.at_push] at body
    first
    | cases h
      obtain ⟨_,cod⟩ := body.regular (g.push dom).valid
      exact .lam dom cod body
    | cases w <;> cases h
      exact .pi dom body
  | app q t x =>
    rw [Expr.inferWith] at h
    obtain ⟨z,ht,h⟩ := Option.bind_eq_some_iff.mp h
    cases z <;> try contradiction
    obtain ⟨w,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    rename_i e
    cases h
    rw [Expr.atLevels,Expr.at_open,e.1]
    exact g.apply (inferredType ρ g ht) (inferredType ρ g hx) (Expr.fits_conv (program ds) ρ e.2)
termination_by sizeOf t

/-- Check the symbolic definition once. Exhausting the bounded search
for a common β reduct does not refute conversion. -/
def checkDef (L : Labels p) (ds : Library d) (fuel : Nat) (e : Scheme.Definition d) : Bool :=
  let Γ := fun i => Expr.read L (types ds i)
  let infer := Expr.inferWith (Expr.fits fuel) Γ
  Usage.check (n := 0) (signature ds) e.term Budget.empty &&
    match infer (Expr.read L e.type), infer (Expr.read L e.term) with
    | some (.univ _), some a => Expr.fits fuel a (Expr.read L e.type)
    | _, _ => false

theorem soundDef {L : Labels p} {e : Scheme.Definition d}
    (ρ : Val p) (ha : admit (table (assign L ρ) ds) = true)
    (ty : types (table (assign L ρ) ds) = fun i => (types ds i).levels (assign L ρ))
    (ok : checkDef L ds fuel e = true) :
    Checked (table (assign L ρ) ds) .empty (e.term.levels (assign L ρ))
      (e.type.levels (assign L ρ)) Budget.empty := by
  let f := assign L ρ
  have ctx : Expr.context ρ (fun i => Expr.read L (types ds i)) = types (table f ds) :=
    (funext fun _ => Expr.at_read _ _ _).trans ty.symm
  have ready : Ready (table f ds) (n := 0) (Expr.context ρ (fun i => Expr.read L (types ds i))) := by
    erw [ctx]
    exact Ready.ofValid (l := .empty) trivial (loaded ha)
  unfold checkDef at ok
  dsimp only at ok
  obtain ⟨paid,h⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨trivial,?_,?_⟩
  · split at h <;> try contradiction
    rename_i u a hu ht
    have typed := HasType.conv (inferredType ρ ready ht) (inferredType ρ ready hu)
      (Expr.fits_conv (program (table f ds)) ρ h)
    erw [ctx,Expr.at_read,Expr.at_read] at typed
    exact typed
  · apply (Usage.check_iff _ _ _).mp
    rw [Usage.check,scan_map]
    exact paid

end Linea.Core.Mixed.Spec
