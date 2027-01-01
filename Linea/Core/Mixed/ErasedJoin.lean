import Linea.Core.Mixed.ErasedJoinParallel
import Linea.Core.Mixed.ErasedPaths

/-! Transfer the parallel diamond to compatible runtime paths. A
single runtime step from an erasure is parallel, and a parallel step
can be scheduled using only bodies and live application operands. -/
namespace Linea.Core.Mixed.Runtime
open Linea.Core.Runtime (dummy erase again demand)
variable {d n : Nat} {ds : Library d} {a c f g x y : Term (d+n)} {q : Grade}

private theorem app_fixed (h : erase (.app q f x) = .app q f x) :
    Masked q x ∧ erase f = f ∧ erase x = x := by
  rw [erase] at h
  obtain ⟨_,hf,hx⟩ := Term.app.inj h
  split at hx
  · cases hx
    exact ⟨fun _ => rfl,hf,rfl⟩
  · exact ⟨by intro; contradiction,hf,hx⟩

private theorem parallel_move (h : Move ds x y) (hx : erase x = x) : Together ds x y := by
  induction h with
  | rule r =>
    obtain ⟨_,_,_,rfl⟩ := root_shape r
    obtain ⟨z,hf,hx⟩ := app_fixed hx
    exact .iota z r (.same hf) (.same hx) r
  | beta =>
    obtain ⟨z,hf,hx⟩ := app_fixed hx
    rw [erase] at hf
    exact .beta z (.same (Term.lam.inj hf).2.2) (.same hx)
  | body _ ih =>
    rw [erase] at hx
    exact .lam (ih (Term.lam.inj hx).2.2)
  | left _ ih =>
    obtain ⟨z,hf,hx⟩ := app_fixed hx
    exact .app z (ih hf) (.same hx)
  | right _ _ ih =>
    obtain ⟨z,hf,hx⟩ := app_fixed hx
    exact .app z (.same hf) (ih hx)

private theorem moves_app (z : Masked q x) (p : Together ds x y)
    (hf : Moves ds f g) (hx : Moves ds x y) : Moves ds (.app q f x) (.app q g y) := by
  have l := hf.map (S := Move ds) (fun t => .app q t x) Move.left
  by_cases e : q = .zero
  · rw [z.next p e,← z e]
    exact l
  · exact l.trans (hx.map (Term.app q g) (Move.right e))

private theorem Together.moves (h : Together ds x y) : Moves ds x y := by
  induction h with
  | var | hole => exact .nil
  | @lam _ _ _ q _ ih => exact ih.map (Term.lam q dummy) Move.body
  | app z _ v hf hx => exact moves_app z v hf hx
  | @beta _ _ _ _ _ q z _ v hb hx =>
    exact (moves_app z v (hb.map (Term.lam q dummy) Move.body) hx).snoc .beta
  | iota z _ _ v t hf hx => exact (moves_app z v hf hx).snoc (.rule t)

private theorem parallel_path (p : Moves ds x y) (h : erase x = x) :
    Path (Together ds) x y ∧ erase y = y := by
  induction p with
  | nil => exact ⟨.nil,h⟩
  | snoc _ r ih =>
    have m := parallel_move r ih.2
    exact ⟨ih.1.snoc m,m.fixed.2⟩

private theorem moves_path (h : Path (Together ds) x y) : Moves ds x y := by
  induction h with
  | nil => exact .nil
  | snoc _ r ih => exact ih.trans r.moves

private theorem strip (ok : admit ds = true) (h : Path (Together ds) a c)
    (e : Together ds a x) : ∃ y, Together ds c y ∧ Path (Together ds) x y := by
  induction h with
  | nil => exact ⟨_,e,.nil⟩
  | snoc _ g ih =>
    obtain ⟨_,r,s⟩ := ih
    obtain ⟨_,t,u⟩ := g.diamond ok r
    exact ⟨_,t,s.snoc u⟩

private theorem joinPaths (ok : admit ds = true) (h : Path (Together ds) a c)
    (e : Path (Together ds) a x) : ∃ y, Path (Together ds) c y ∧ Path (Together ds) x y := by
  induction e with
  | nil => exact ⟨_,.nil,h⟩
  | snoc _ g ih =>
    obtain ⟨_,r,s⟩ := ih
    obtain ⟨_,t,u⟩ := strip ok s g
    exact ⟨_,r.snoc t,u⟩

/-- Any two finite reductions from an erasure have a common continuation.
No typing or payment premise is needed, and the term may be open. -/
theorem confluence (ok : admit ds = true) (p : Moves ds (erase a) x)
    (q : Moves ds (erase a) y) : ∃ t, Moves ds x t ∧ Moves ds y t := by
  obtain ⟨_,l,r⟩ := joinPaths ok (parallel_path p (again _)).1 (parallel_path q (again _)).1
  exact ⟨_,moves_path l,moves_path r⟩

private theorem stop {α : Type} {R : α → α → Prop} {a b : α}
    (nf : ∀ t, ¬ R a t) (p : Path R a b) : a = b := by
  induction p with
  | nil => rfl
  | snoc _ e ih => cases ih; exact (nf _ e).elim

theorem stop_eq (nf : ∀ t, ¬ Move ds x t) (p : Moves ds x y) : x = y :=
  stop nf p

/-- Any reached irreducible answer can be reached again from each finite
prefix. This does not constrain the length or choice of that continuation. -/
theorem continuation (ok : admit ds = true) (p : Moves ds (erase a) x)
    (q : Moves ds (erase a) y) (nf : ∀ t, ¬ Move ds y t) : Moves ds x y := by
  obtain ⟨t,l,r⟩ := confluence ok p q
  exact (stop_eq nf r).symm ▸ l

/-- A paid source convertible to a normal term whose erasure also stops
gives a common destination and the same allowance after every prefix. -/
theorem observation {u : Budget n} (ok : admit ds = true)
    (pay : Usage.Demand (signature ds) a u) (eq : Conv (program ds) a c)
    (normal : ∀ ⦃t⦄, Step (program ds) c t → False)
    (erased : ∀ t, ¬ Move ds (erase c) t)
    (pre : Moves ds (erase a) x) :
    Moves ds x (erase c) ∧ Usage.Demand (signature ds) x u := by
  have load := loaded ok
  obtain ⟨_,p,q⟩ := join_loaded load eq
  rw [← stop (@normal) q] at p
  exact ⟨continuation ok pre (simulate ok pay p) erased,
    residual load ((demand _).mpr pay) pre⟩

end Linea.Core.Mixed.Runtime
