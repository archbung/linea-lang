import Linea.Core

namespace Linea.Console
open Core Core.Checker Core.Dispatch
variable {d : Nat} {ds : Library d}

/-- All machine inputs are closed over the same admitted declaration table. -/
abbrev Ok (ds : Library d) (t a : Term d) := Judgment ds .empty t a Budget.empty
abbrev Ty (ds : Library d) (t a : Term d) := Typing ds .empty t a
abbrev NF (ds : Library d) (t : Term d) := Mixed.Marked.Normal ds.program (n := 0) t
abbrev slot (i : Fin d) := head (n := 0) i
def arrow (a b : Term d) : Term d := .pi .one a b.weaken
def call (f x : Term d) := Term.app .one f x

variable {f x y a b c : Term d}

theorem ready (ok : ds.admit = true) : Mixed.Ready ds (n := 0) ds.types :=
  Mixed.Ready.ofValid (l := .empty) trivial (Library.loaded ok)

theorem useApp {q} (hf : Usage.Demand (n := 0) ds.signature f (Budget.empty : Budget 0))
    (hx : Usage.Demand (n := 0) ds.signature x (Budget.empty : Budget 0)) :
    Usage.Demand (n := 0) ds.signature (.app q f x) (Budget.empty : Budget 0) := by
  have hh := hf.app (q := q) (fun _ => hx)
  have e : Budget.add (Budget.empty : Budget 0) (Budget.scale q Budget.empty) = Budget.empty :=
    funext fun i => Fin.elim0 i
  rwa [e] at hh

theorem applyOk (hf : Ok ds f (arrow a b)) (hx : Ok ds x a) :
    Ok ds (call f x) b := by
  have ht := (ready hf.admitted).apply (b := b.weaken) hf.checks.typed hx.checks.typed (.refl _)
  rw [Term.instantiate_weaken] at ht
  exact ⟨hf.admitted,trivial,ht,useApp hf.checks.usage hx.checks.usage⟩

/-- Inversion for a nondependent constructor field through arbitrary conversions. -/
theorem peel (ok : ds.admit = true) (hf : Ty ds f (arrow a b))
    (h : Ty ds (call f x) c) : Ty ds x a ∧ Mixed.Conv ds.program (n := 0) b c := by
  have w := ready ok
  have p : Mixed.Principal ds (n := 0) ds.types f (.pi .one a b.weaken) :=
    ⟨hf, fun h' => Mixed.Typed.unique w hf h'⟩
  obtain ⟨hx,r⟩ := p.advance w ⟨_,h⟩
  rw [Term.instantiate_weaken] at r
  exact ⟨hx, r.unique h⟩

theorem twoFields (ok : ds.admit = true) (hf : Ty ds f (arrow a (arrow b c)))
    (h : Ty ds (call (call f x) y) t) :
    Ty ds x a ∧ Ty ds y b ∧ Mixed.Conv ds.program (n := 0) c t := by
  obtain ⟨_,_,u,_,_⟩ := h.app_inv
  have hx := (peel ok hf u).1
  have g := (ready ok).apply (b := (arrow b c).weaken) hf hx (.refl _)
  rw [Term.instantiate_weaken] at g
  exact ⟨hx,peel ok g h⟩

theorem lastPaid (r : Usage.Running ds.signature (n := 0) f) (h : Ok ds (call f x) c) :
    Usage.Demand (n := 0) ds.signature x (Budget.empty : Budget 0) := by
  obtain ⟨_,v,_,hx,_⟩ := r.split (q := .one) h.checks.usage
  have e : v = Budget.empty := funext fun i => Fin.elim0 i
  exact e ▸ hx (by decide)

/-- Compare actual family and constructor levels and every binder grade. -/
abbrev Layout (d : Nat) := List (Fin d × List Grade)
def layout (D : Family d) : Layout d :=
  D.ctors.map (fun k => (k.key.level, ctorGrades D k))

def matchesTable (ds : Library d) (i : Fin d) (rows : Layout d) : Bool :=
  ds.any fun
    | .data a => decide (a.family.key.level = i ∧ layout a.family = rows)
    | .codata _ => false

/-- Matching a protocol layout always recovers an actual data block,
even in a table that also contains receivers. -/
theorem matchesTable_iff {i : Fin d} {rows : Layout d} :
    matchesTable ds i rows = true ↔
      ∃ a, Mixed.Block.data a ∈ ds ∧ a.family.key.level = i ∧ layout a.family = rows := by
  rw [matchesTable,List.any_eq_true]
  constructor
  · rintro ⟨a,mem,h⟩
    cases a with
    | data D => exact ⟨D,mem,of_decide_eq_true h⟩
    | codata => contradiction
  · rintro ⟨a,mem,h⟩
    exact ⟨_,mem,decide_eq_true h⟩

theorem inspect {i : Fin d} {rows : Layout d} (ok : ds.admit = true)
    (table : matchesTable ds i rows = true) {us : Args d}
    (ty : Ty ds x (applyArgs (slot i) us)) (nf : NF ds x) :
    ∃ j xs, (j, List.map Prod.fst xs) ∈ rows ∧ x = applyArgs (slot j) xs := by
  obtain ⟨_,mem,rfl,rfl⟩ := matchesTable_iff.mp table
  obtain ⟨k,hk,xs,rfl,g⟩ := Mixed.canonicalData (us := us) (Library.loaded ok) mem ty nf
  exact ⟨_,xs,List.mem_map.mpr ⟨k,hk,by rw [g]⟩,rfl⟩

def tag (ds : Library d) (i : Fin d) (a : Term d) : Bool :=
  decide (ds.types (Slot.decl (n := 0) i) = a) && Usage.check (n := 0) ds.signature (slot i) (Budget.empty : Budget 0)

theorem tagOk {i : Fin d} (ok : ds.admit = true) (h : tag ds i a = true) :
    Ok ds (slot i) a := by
  obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp h
  cases (of_decide_eq_true r).symm
  exact ⟨ok,trivial,.var,Usage.check_iff .. |>.mp s⟩

end Linea.Console
