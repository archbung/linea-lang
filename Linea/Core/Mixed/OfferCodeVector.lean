import Linea.Core.Mixed.OfferCode

/-! A method vector has a unique head and tail. At a limit the very
same two projections supply witnesses at all finite depths. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations
open GraphCode (sigma sigmaU sigmaH)
variable {u d : Nat} {α : Type} {ms : List α} {A : α → D}

theorem vector_small (h : ∀ m ∈ ms, H (A m) (atom (.u u))) :
    H (vector (ms.map A)) (atom (.u u)) := by
  induction ms with
  | nil => exact enter (.eqty rfl)
  | cons m ms ih =>
    rw [List.forall_mem_cons] at h
    exact sigmaU h.1 (.cst _) fun _ _ => ih h.2

private theorem tail_small {a c x : D} (h : H (sigma a fun _ => c) (atom (.u u)))
    (hx : H x a) : H c (atom (.u u)) := by
  have g := h.graph
  unfold sigma at g
  generalize dom _ = P at g
  cases g <;> simp only [atom,node_eq,reduceCtorEq,true_and,false_and] at * <;>
    try contradiction
  rename_i d f e
  rcases e with ⟨rfl,rfl⟩
  have ht := f x ((readG d).mp hx)
  rw [beta (.cst _)] at ht
  exact enter ht

private theorem vector_pack {ys : List D} (hu : H (vector (ms.map A)) (atom (.u u)))
    (len : ys.length = ms.length)
    (h : ∀ m (j : Nat), ms[j]? = some m → ∃ x, ys[j]? = some x ∧ H x (A m)) :
    H (pack ys) (vector (ms.map A)) := by
  induction ms generalizing ys with
  | nil =>
    cases ys with
    | nil => exact pathH.mpr ⟨rfl,rfl⟩
    | cons => contradiction
  | cons m ms ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨x,hx,hx'⟩ := h m 0 rfl
      cases hx
      exact (sigmaH hu (.cst _)).mpr
        ⟨_,_,hx',ih (tail_small hu hx') (Nat.succ.inj len) (fun m j => h m (j+1)),rfl⟩

private theorem vector_project {w : D} {m : α} {j : Nat}
    (hu : H (vector (ms.map A)) (atom (.u u))) (hw : H w (vector (ms.map A)))
    (hm : ms[j]? = some m) : H (Graph.project j w) (A m) := by
  induction ms generalizing j w with
  | nil => simp at hm
  | cons a ms ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := (sigmaH hu (.cst _)).mp hw
    cases j with
    | zero => cases hm; exact hx
    | succ j => exact ih (tail_small hu hx) hy (j := j) hm

theorem vector_meet {P : Nat → α → D}
    (hu : ∀ m ∈ ms, H (A m) (atom (.u u)))
    (hp : ∀ n m, m ∈ ms → H (P n m) (atom (.u u)))
    (meet : ∀ m ∈ ms, ∀ x, H x (A m) ↔ ∀ n, H x (P n m)) (w : D) :
    H w (vector (ms.map A)) ↔ ∀ n, H w (vector (ms.map (P n))) := by
  induction ms generalizing w with
  | nil => exact ⟨fun h _ => h,fun h => h 0⟩
  | cons m ms ih =>
    have head := meet m (.head _)
    have tail := ih (fun a ha => hu a (.tail _ ha)) (fun n a ha => hp n a (.tail _ ha))
      (fun a ha => meet a (.tail _ ha))
    have h := sigmaH (w := w) (vector_small hu) (.cst _)
    have p (n : Nat) := sigmaH (w := w) (vector_small (hp n)) (.cst _)
    constructor
    · intro hw n
      obtain ⟨x,y,hx,hy,eq⟩ := h.mp hw
      exact (p n).mpr ⟨x,y,(head x).mp hx n,(tail y).mp hy n,eq⟩
    · intro hw
      obtain ⟨x,y,_,_,eq⟩ := (p 0).mp (hw 0)
      have both (n : Nat) : H x (P n m) ∧ H y (vector (ms.map (P n))) := by
        obtain ⟨a,c,ha,hc,e⟩ := (p n).mp (hw n)
        obtain ⟨rfl,rfl⟩ := (node_eq.mp (eq.symm.trans e)).2
        exact ⟨ha,hc⟩
      exact h.mpr ⟨x,y,(head x).mpr fun n => (both n).1,(tail y).mpr fun n => (both n).2,eq⟩

variable {cat : Catalog d} {B : Receiver d} {e : Val (d+B.arity)} {X : D → D} {i w : D}

theorem offers_pack {ys : List D} (hu : H (offers cat B e X i) (atom (.u u)))
    (len : ys.length = B.methods.length)
    (h : ∀ m (j : Nat), B.methods[j]? = some m → ∃ x, ys[j]? = some x ∧
      H x (offer cat none m.result (ext B.index e i) (carrier B.index.isSome X))) :
    H (pack ys) (offers cat B e X i) := vector_pack hu len h

theorem offers_project {m : Method d B.index.isSome (depth B.arity B.index.isSome)} {j : Nat}
    (hu : H (offers cat B e X i) (atom (.u u))) (hw : H w (offers cat B e X i))
    (hm : B.methods[j]? = some m) :
    H (Graph.project j w) (offer cat none m.result (ext B.index e i) (carrier B.index.isSome X)) :=
  vector_project (ms := B.methods) (m := m)
    (A := fun a => offer cat none a.result (ext B.index e i) (carrier B.index.isSome X)) hu hw hm

end Linea.Core.Mixed.Real
