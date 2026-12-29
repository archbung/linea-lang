import Linea.Core.Semantics.Parameters

namespace Linea.Core.Semantics

/-! The table is evaluated simultaneously, starting with arbitrary empty
family slots. Each pass fixes at least one more level. -/
namespace GraphStable
open Operations GraphBase GraphCode GraphBuild Meaning
open Domain (D Val push lam emp)

variable {d n : Nat} {b : Bool}

def Agree (p : Fin n → Prop) (e f : Val n) :=
  ∀ j, p j → e j = f j

theorem Agree.more {p : Fin n → Prop} {e f : Val n}
    (h : Agree p e f) (x : D) {v : Prop} :
    Agree (Slot.cons v p) (push e x) (push f x) := by
  intro j hj
  cases j using Fin.cases with
  | zero => rfl
  | succ j => exact h j hj

theorem termEq {p : Fin n → Prop} {e f : Val n} {t : Term n}
    (s : Within p t) (h : Agree p e f) : den t e = den t f := by
  induction t with
  | var => exact h _ s
  | univ => rfl
  | app _ _ _ ih jh => rw [den, den, ih s.1 h, jh s.2 h]
  | pi _ _ _ ih jh | lam _ _ _ _ jh =>
    rw [den, den]
    try rw [ih s.1 h]; apply congrArg (Domain.node .pi _)
    exact congrArg lam (funext fun x => jh s.2 (h.more x))

variable {p : Fin (d+n) → Prop} {e f : Val (d+n)}

theorem indexEq {j : Index d b n} (s : j.supported p) (h : Agree p e f) :
    index j e = index j f := by
  cases j with
  | none => rfl
  | atTerm t => exact termEq (t := t) s h

theorem telescopeEq {fs : Fields d b n} (s : fs.independent p)
    (h : Agree p e f) (C : D → D) (k i u : D) :
    telescope C k i fs e u = telescope C k i fs f u := by
  induction fs generalizing u with
  | result j =>
    rw [telescope, telescope, indexEq (j := j) s h]
  | field _ a fs ih =>
    rw [telescope, telescope, termEq (t := a) s.1 h]
    exact congrArg (sigma _) (funext fun x => ih s.2 (h.more x) u)
  | child _ j fs ih =>
    rw [telescope, telescope, indexEq (j := j) s.1 h]
    exact congrArg (sigma _) (funext fun x => ih s.2 (h.more x) _)

theorem layerEq {cs : List (Constructor d b n)}
    (s : ∀ c ∈ cs, c.fields.independent p) (h : Agree p e f) (C : D → D) (k i : D) :
    layer C k i e cs = layer C k i f cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.forall_mem_cons] at s
    rw [layer, layer, ih s.2]
    apply congrArg (sigma _)
    funext t
    rw [telescopeEq s.1 h]

theorem codeEq {cs : List (Constructor d b n)}
    (s : ∀ c ∈ cs, c.fields.independent p) (h : Agree p e f) (i : D) :
    code cs e i = code cs f i := by
  unfold code
  apply congrArg (fun r => sized r _ i)
  unfold payload
  apply congrArg Domain.fixD
  funext r
  apply congrArg lam
  funext k
  apply congrArg lam
  exact funext fun j => layerEq s h _ _ j

theorem bindEq {p : Fin d → Prop} {g u : Val d} (ps : Parameters d n)
    (op : Val (d+n) → D) (a : Agree (allowed (n := 0) p) g u)
    (h : ∀ e f, Agree (allowed p) e f → op e = op f) :
    GraphBuild.bind ps op g = GraphBuild.bind ps op u := by
  induction ps with
  | nil => exact h g u a
  | snoc ps _ ih =>
    apply ih
    intro e f he
    apply congrArg lam
    funext x
    apply h
    rw [Uses.push]
    exact he.more x

variable {ds : Library d} {F : Family d}

theorem interpEq {g u : Val d} (ok : ds.admit = true) (m : F ∈ ds)
    (h : Agree (allowed (n := 0) (fun j => j.val < F.key.level.val)) g u) :
    interp F g = interp F u := by
  apply bindEq _ _ h
  intro e f a
  have eq := codeEq (fun c mc => Library.independent ok m (c := c) mc) a
  unfold fork
  split
  · exact congrArg lam (funext eq)
  · exact eq _

/-- Constructor and eliminator operations are independent of the supplied
family codes. Only earlier family slots can affect the next code. -/
theorem worldEq (ok : ds.load = true) {A B : Family d → D} {l : Nat}
    (h : ∀ E ∈ ds, E.key.level.val < l → A E = B E) :
    Agree (allowed (n := 0) (fun j : Fin d => j.val < l)) (world ds A) (world ds B) := by
  intro i hi
  obtain ⟨k,T,mem,rfl⟩ := Library.covers ok i
  rw [allowed,Slot.split_decl] at hi
  rw [Meaning.pin (codes := A),Meaning.pin (codes := B)]
  obtain ⟨E,m,row⟩ := List.mem_flatMap.mp mem
  rw [Family.entries,List.mem_append,List.mem_cons] at row
  rcases row with (eq|row)|row
  · cases eq
    rw [getType ok m,getType ok m,h E m hi]
  · obtain ⟨c,mc,eq⟩ := List.mem_map.mp row
    cases eq
    rw [getCtor ok m mc,getCtor ok m mc]
  · obtain ⟨r,mr,eq⟩ := List.mem_map.mp row
    cases eq
    rw [getElim ok m mr,getElim ok m mr]

def approx (ds : Library d) : Nat → Family d → D
  | 0, _ => emp
  | k+1, F => interp F (world ds (approx ds k))

theorem fixedBelow (ok : ds.admit = true) (k : Nat) (m : F ∈ ds)
    (lt : F.key.level.val < k) : approx ds k F = approx ds (k+1) F := by
  induction k generalizing F with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ k ih =>
    apply interpEq ok m
    apply worldEq (Library.loaded ok)
    intro E me earlier
    exact ih me (Nat.lt_of_lt_of_le earlier (Nat.le_of_lt_succ lt))

def codes (ds : Library d) := approx ds d

theorem stable (h : ds.admit = true) (m : F ∈ ds) :
    codes ds F = interp F (world ds (codes ds)) :=
  fixedBelow h d m F.key.level.isLt

end GraphStable

end Linea.Core.Semantics
