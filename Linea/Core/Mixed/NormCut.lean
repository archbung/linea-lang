import Linea.Core.Mixed.MarkedLaws
import Linea.Core.Mixed.ReceiverInject

/-! Finite tests for receivers. At every future local context, test the
contractum of each actual observation redex at the *expected* carrier.
The observer arguments and producer arguments can differ. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args applyArgs)
variable {d n k m : Nat} {ds : Library d}

/-- Supply the index slot only when the method binds one. The default
makes the test total on malformed inputs. Valid indexed uses supply it. -/
def methodSubstAt (b : Bool) (p : Subst (d+k) (d+n)) (i : Option (Term (d+n))) :
    Subst (d+depth k b) (d+n) :=
  match b with
  | false => p
  | true => Slot.cons (i.getD (.univ 0)) p

def methodSubst (B : Receiver d) (p : Subst (d+B.arity) (d+n)) (i : Option (Term (d+n))) :=
  methodSubstAt (d := d) B.index.isSome p i

def observeAt (M : Ordinary (program ds)) (B : Receiver d)
    (p : Subst (d+B.arity) (d+n)) (X : FamilyAt d n) : FamilyAt d n :=
  fun s i x => StronglyNormalizing (program ds) x ∧
    ∀ {k} (r : Ren _ (d+k)), LocalRen r →
      ∀ y, Steps (program ds) (x.rename r) y →
      ∀ a ∈ B.methods, ∀ (xs : Args (d+k)) z,
        step (program ds) (.app a.grade (applyArgs a.key.term xs) y) = some z →
        resultAt M none (FamilyAt.move X (r ∘ s)) ((B.head.subst p).rename (r ∘ s))
          (methodSubst B (fun j => (p j).rename (r ∘ s)) (i.map (Term.rename r))) a.result z

def cut (M : Ordinary (program ds)) (B : Receiver d)
    (p : Subst (d+B.arity) (d+n)) : Nat → FamilyAt d n
  | 0 => fun _ _ => StronglyNormalizing (program ds)
  | l+1 => observeAt M B p (cut M B p l)

/-- A receiver must pass every finite test, including normalization
even when no observation can fire. -/
def receiver (M : Ordinary (program ds)) (B : Receiver d)
    (p : Subst (d+B.arity) (d+n)) : FamilyAt d n :=
  inter (cut M B p)

variable {M N : Ordinary (program ds)} {B : Receiver d} {p q : Subst (d+B.arity) (d+n)}
  {l : Nat} {s : Ren (d+n) (d+m)} {i j : Option (Term (d+n))}

theorem cut_move (M : Ordinary (program ds)) (B : Receiver d)
    (p : Subst (d+B.arity) (d+n)) (l : Nat) (r : Ren (d+n) (d+m)) :
    @Eq (FamilyAt d m) (FamilyAt.move (cut M B p l) r) (cut M B (fun k => (p k).rename r) l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [cut, ← ih]
    funext k t i x
    simp only [observeAt, FamilyAt.move, Term.rename_rename, Term.rename_subst, Function.comp_def]
    rfl

theorem receiver_move (M : Ordinary (program ds)) (B : Receiver d)
    (p : Subst (d+B.arity) (d+n)) (r : Ren (d+n) (d+m)) :
    @Eq (FamilyAt d m) (FamilyAt.move (receiver M B p) r) (receiver M B (fun k => (p k).rename r)) := by
  unfold receiver
  rw [inter_move]
  simp only [cut_move]

theorem cut_congr
    (h : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ a ∈ B.methods,
      resultAt M none (FamilyAt.move (cut M B p l) r) ((B.head.subst p).rename r)
        (methodSubst B (fun k => (p k).rename r) (i.map (Term.rename r))) a.result =
      resultAt N none (FamilyAt.move (cut N B q l) r) ((B.head.subst q).rename r)
        (methodSubst B (fun k => (q k).rename r) (j.map (Term.rename r))) a.result) :
    cut M B p (l+1) id i = cut N B q (l+1) id j := by
  funext x
  apply propext
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro m r hr y py a ha xs z root
    exact (h r hr a ha) ▸ hx.2 r hr y py a ha xs z root
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro m r hr y py a ha xs z root
    exact (h r hr a ha).symm ▸ hx.2 r hr y py a ha xs z root

theorem cut_rename {r : Ren (d+m) (d+k)} {i : Option (Term (d+m))} {x : Term (d+m)}
    (hr : LocalRen r) (h : cut M B p l s i x) :
    cut M B p l (r ∘ s) (i.map (Term.rename r)) (x.rename r) := by
  cases l with
  | zero => exact hr.sn h
  | succ l =>
    refine ⟨hr.sn h.1, ?_⟩
    intro u t ht y py a ha xs z root
    rw [Term.rename_rename] at py
    have out := h.2 (t ∘ r) (compose (r := r) (s := t) hr ht) y py a ha xs z root
    cases i <;> simp only [Option.map, Term.rename_rename] <;> exact out

theorem receiver_rename {x : Term (d+n)} (hr : LocalRen s) (h : receiver M B p id i x) :
    receiver M B (fun j => (p j).rename s) id (i.map (Term.rename s)) (x.rename s) := by
  simp only [← receiver_move]
  exact fun l => cut_rename hr (h l)

/-- A generated redex expects a producer whose head has no dispatch
code. A safe receiver would instead require code for that very head. -/
private theorem noProducer (ok : load ds = true) {x f z : Term (d+n)} {g : Grade}
    (h : Safe (program ds) x) (e : step (program ds) (.app g f x) = some z) : False := by
  obtain ⟨D,c,_,_,m,eq,_⟩ := parts e
  unfold call at eq
  cases eq
  obtain ⟨_,hd,_⟩ := h.view [] (Dispatch.view_args _ _ _)
  have hr : D ∈ program ds := List.mem_of_find?_eq_some m.elim
  have hc : c ∈ D.arms := List.mem_of_find?_eq_some m.ctor
  have sep := List.all_eq_true.mp (List.all_eq_true.mp (disjoint ok) D hr) c hc
  simp [hd] at sep

private theorem renamedPath {x : Term (d+n)} {y : Term (d+m)}
    (hs : LocalRen s) (path : Steps (program ds) (x.rename s) y) :
    x.rename s = y ∨ ∃ z, Step (program ds) x z ∧ Steps (program ds) (z.rename s) y := by
  induction path with
  | nil => exact .inl rfl
  | snoc _ e ih =>
    rcases ih with rfl | ⟨z,h,q⟩
    · obtain ⟨z,h,rfl⟩ := hs.origin e
      exact .inr ⟨z,h,.nil⟩
    · exact .inr ⟨z,h,.snoc q e⟩

/-- Expansion reflects the first step under the test renaming.
No property of the predicate at smaller depth is needed. -/
theorem observeAt_cand {X : FamilyAt d n} {i : Option (Term (d+m))}
    (ok : load ds = true) : Candidate (program ds) (observeAt M B p X s i) := by
  refine ⟨fun hx => hx.1, ?_, ?_⟩
  · intro x y hx e
    refine ⟨snCandidate.down hx.1 e, ?_⟩
    intro k r hr z path
    have prep : Steps (program ds) (x.rename r) (y.rename r) := by
      rw [Term.rename_eq_subst,Term.rename_eq_subst]
      exact e.subst hr.fixed.images
    exact hx.2 r hr z (prep.trans path)
  · intro x safe ih
    refine ⟨.intro _ (fun y h => (ih y h).1), ?_⟩
    intro k r hr y path a ha xs z root
    rcases renamedPath hr path with rfl | ⟨u,e,q⟩
    · exact (noProducer ok (safe.rename hr) root).elim
    · exact (ih u e).2 r hr y q a ha xs z root

theorem cut_cand {i : Option (Term (d+m))} (ok : load ds = true) :
    Candidate (program ds) (cut M B p l s i) := by
  cases l with
  | zero => exact snCandidate
  | succ l => exact observeAt_cand ok

/-- A single observation at the intersection is exactly all finite
successor tests. The zero test is already part of each successor. -/
theorem receiver_iff {i : Option (Term (d+m))} {x : Term (d+m)} :
    receiver M B p s i x ↔ observeAt M B p (receiver M B p) s i x := by
  constructor
  · intro h
    refine ⟨h 0, ?_⟩
    intro k r hr y path a ha xs z root
    exact (resultAt_inter (fun l => FamilyAt.move (cut M B p l) (r ∘ s))).mpr
      fun l => (h (l+1)).2 r hr y path a ha xs z root
  · intro h l
    cases l with
    | zero => exact h.1
    | succ l =>
      refine ⟨h.1, ?_⟩
      intro k r hr y path a ha xs z root
      exact (resultAt_inter (fun t => FamilyAt.move (cut M B p t) (r ∘ s))).mp
        (h.2 r hr y path a ha xs z root) l

theorem receiver_fixed (M : Ordinary (program ds)) (B : Receiver d)
    (p : Subst (d+B.arity) (d+n)) :
    @Eq (FamilyAt d n) (receiver M B p) (observeAt M B p (receiver M B p)) := by
  funext m s i x
  exact propext receiver_iff

theorem receiver_cand {i : Option (Term (d+m))} (ok : load ds = true) :
    Candidate (program ds) (receiver M B p s i) := by
  have e : receiver M B p s i = observeAt M B p (receiver M B p) s i :=
    funext fun _ => propext receiver_iff
  rw [e]
  exact observeAt_cand ok

end Linea.Core.Mixed.Marked
