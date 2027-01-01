import Linea.Core.Mixed.NormCover
import Linea.Core.Mixed.NormCut

/-! A receiver node covers every supported method at each index in a
renaming-stable family. Successor obligations return to this family. -/
namespace Linea.Core.Mixed.Marked
variable {d n m : Nat} {ds : Library d}

structure AllMethods (M : Ordinary (program ds)) (B : Receiver d)
    (p : Subst (d+B.arity) (d+n)) (I : Indices d n) (R : Rel d) : Prop where
  rename : ∀ {m l} (r : Ren (d+n) (d+m)) (s : Ren (d+m) (d+l)),
    LocalRen r → LocalRen s → ∀ i, I r i → I (s ∘ r) (i.map (Term.rename s))
  methods : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ i, I r i → ∀ a ∈ B.methods,
    ResultCover M R (Indices.move I r) ((B.head.subst p).rename r)
      (methodSubst B (fun k => (p k).rename r) i) a.result

theorem AllMethods.move {M : Ordinary (program ds)} {B : Receiver d}
    {p : Subst (d+B.arity) (d+n)} {I : Indices d n} {R : Rel d}
    {r : Ren (d+n) (d+m)} (h : AllMethods M B p I R) (hr : LocalRen r) :
    AllMethods M B (fun k => (p k).rename r) (Indices.move I r) R := by
  refine ⟨fun s t hs ht => h.rename (s ∘ r) t (compose (r := r) (s := s) hr hs) ht, ?_⟩
  intro l s hs i hi a ha
  simp only [← Term.rename_subst, Term.rename_rename]
  exact h.methods (s ∘ r) (compose (r := r) (s := s) hr hs) i hi a ha

end Linea.Core.Mixed.Marked
