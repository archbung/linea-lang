import Linea.Core.LiteralSoundness
import Linea.Core.Mixed.Static

namespace CoreTests.LiteralSoundness
open Linea.Core

private def S : Signature 0 := ⟨Fin.elim0, Fin.elim0⟩

-- A reduces to U₁. The argument U₀ in B needs that conversion.
private def A : Term 0 := .app .one (.lam .one (.univ 2) (.var 0)) (.univ 1)
private def B : Term 0 := .app .zero (.lam .zero A (.univ 0)) (.univ 0)
private def locals : Locals 0 1 := .push .empty B

private theorem valid : locals.Valid S (betaConversion 0) := by
  have dom : HasType 0 (betaConversion 0) (n := 0) S.types A (.univ 2) :=
    .app (b := .univ 2) .univ .univ (.lam .univ .univ (.var (i := 0))) .univ
  have eq : Beta A (.univ 1) := .step
  exact ⟨trivial, 1, .app dom .univ (.lam dom .univ .univ) (.conv .univ dom eq.symm)⟩

-- Lookup of x : B still succeeds under a lambda. The type of the body
-- must itself be formed to derive the lambda rule.
private def term : Term 1 := .lam .zero (.univ 0) (.var 1)
private def result : Term 1 := .pi .zero (.univ 0) B.weaken.weaken

theorem noLiteralLookup {ok : Fin 1 → Bool} (scope : Literal.inScope ok term = true) :
    ¬ Literal.Valid (d := 0) (n := 1) (locals.context S) ok := by
  intro v
  obtain ⟨_, h⟩ := v 0 (by simp only [term, Literal.inScope, Bool.true_and] at scope; exact scope)
  have e := Literal.complete h
  have bad : Literal.infer (locals.context S) (locals.context S 0) = none := rfl
  rw [bad] at e
  contradiction

theorem betaLocal :
    ¬ locals.Valid S (Literal.literal 0) ∧
    HasType 0 (betaConversion 0) (locals.context S) term result ∧
    ∃ i, HasType 0 (betaConversion 0) (locals.context S) result (.univ i) := by
  constructor
  · rintro ⟨_, _, h⟩
    have e := Literal.complete h
    have bad : Literal.infer S.types B = none := rfl
    rw [show Locals.context S .empty = S.types from rfl, bad] at e
    contradiction
  · exact Literal.infer_sound (fun e _ => Beta.subst e _) (fun i => Fin.elim0 i) valid rfl

-- Every loaded library discharges the stability and signature premises.
theorem generated {d n} {ds : Library d} (ok : Mixed.load ds = true) {l : Locals d n}
    (v : l.Valid (Mixed.signature ds) (Mixed.Conv (Mixed.program ds))) {t a : Term (d+n)}
    (h : Literal.infer (l.context (Mixed.signature ds)) t = some a) :
    HasType d (Mixed.Conv (Mixed.program ds)) (l.context (Mixed.signature ds)) t a :=
  (Literal.infer_sound (C := Mixed.Conv (Mixed.program ds)) (S := Mixed.signature ds)
    (fun e p => Mixed.Conv.subst e p) (Mixed.formedTypes ok) v h).1

end CoreTests.LiteralSoundness
