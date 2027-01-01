import Linea.Core.Semantics.Parameters

namespace Linea.Core.Semantics

/-! Agreement on earlier levels suffices for terms and graph codes. -/
namespace GraphStable
open Operations GraphBase GraphCode GraphBuild
open Domain (D Val push lam)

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

end GraphStable

end Linea.Core.Semantics
