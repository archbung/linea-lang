import Linea.Core.Mixed.ErasedRootBase

/-! `eraseIntroContract` uses the payment of the compiled template.
The callback and transition offer agree after erasure. Every other
local of the template has grade zero, even on unpaid raw spines. -/
namespace Linea.Core.Mixed.Runtime
open Dispatch (Args arg parameters applyArgs)
open Linea.Core.Runtime (erase eraseArg eraseApplyArgs again mask)
open Usage Budget

variable {d n k : Nat} {ds : Library d} {B : Receiver d} {I : Intro d}
  {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat}
  {t : Term (d+(depth B.arity B.index.isSome+3))} {ys : Args (d+n)}

private theorem liveArg {q : Grade} {i : Nat} (live : q ≠ .zero)
    (grade : (ys.map Prod.fst)[i]? = some q) :
    arg (ys.map eraseArg) i = erase (arg ys i) := by
  rw [List.getElem?_map] at grade
  simp only [arg,List.getElem?_map]
  cases h : ys[i]? with
  | none => simp [h] at grade
  | some a =>
    obtain ⟨w,x⟩ := a
    simp [h] at grade
    subst w
    simp [eraseArg,mask,live]

theorem eraseRollArg {j : Nat} (hj : j < B.methods.length)
    (hy : ys.map Prod.fst = rollGrades B) :
    arg (ys.map eraseArg) ((observerGrades B).length+j) =
      erase (arg ys ((observerGrades B).length+j)) := by
  apply liveArg (q := .one) (by decide)
  rw [hy,rollGrades,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_replicate_of_lt hj]

private theorem eraseOffer {j : Nat} (hj : j < B.methods.length)
    (hy : ys.map Prod.fst = introGrades B) :
    erase (offer B j (ys.map eraseArg)) = erase (offer B j ys) := by
  have transition : arg (ys.map eraseArg) (B.arity+1+j) = erase (arg ys (B.arity+1+j)) := by
    apply liveArg (q := .many) (by decide)
    rw [hy,introGrades,List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by simp),
      List.length_replicate,Nat.add_sub_cancel_left,List.getElem?_replicate_of_lt hj]
  let l := depth (B.arity+1+B.methods.length) B.index.isSome
  have seed : arg (ys.map eraseArg) l = erase (arg ys l) := by
    apply liveArg (q := .one) (by decide)
    rw [hy,introGrades]
    have len : (List.replicate (B.arity+1) Grade.zero ++
        List.replicate B.methods.length Grade.many ++
        (if B.index.isSome then [Grade.zero] else [])).length = l := by
      by_cases e : B.index.isSome = true <;> simp [l,e,depth,Nat.add_assoc]
    rw [List.getElem?_append_right (by rw [len]; exact Nat.le_refl _),len,Nat.sub_self]
    rfl
  dsimp only [l] at seed
  dsimp only [offer]
  rw [seed,transition]
  by_cases e : B.index.isSome = true <;> simp [currentIndex,e,applyArgs,erase]

private theorem eraseCallback (B : Receiver d) (I : Intro d) (ys : Args (d+n)) :
    erase (callback B I (ys.map eraseArg)) = erase (callback B I ys) := by
  have e : callback B I (ys.map eraseArg) = erase (callback B I ys) := by
    rw [callback,callback,eraseApplyArgs,List.map_take]
    rfl
  rw [e,again]

-- Compare substitutions only on globals and the two paid locals.
private theorem eraseTemplate {body : Term (d+(k+3))}
    {s r : Subst (d+k) (d+n)} {S T g f x y : Term (d+n)}
    (pay : Usage.Demand (signature ds) body (extend .one (extend .many empty)))
    (hs : Fixed s) (hr : Fixed r) (hg : erase g = erase f) (hx : erase x = erase y) :
    erase (applyTemplate body s S g x) = erase (applyTemplate body r T f y) := by
  rw [applyTemplate,applyTemplate,Core.Runtime.subst,Core.Runtime.subst]
  apply Core.Runtime.agree body (Core.Runtime.funded pay)
  rw [allowance_extend,allowance_extend]
  intro i live
  cases i using Fin.cases with
  | zero => exact hx
  | succ i =>
    cases i using Fin.cases with
    | zero => exact hg
    | succ i =>
      change allowance (d := d) (empty : Budget (k+1)) i ≠ .zero at live
      change erase (Slot.cons S s i) = erase (Slot.cons T r i)
      cases i using Slot.cases (d := d) (n := k+1) with
      | l i => rw [allowance,Slot.split_loc] at live; exact (live rfl).elim
      | g j =>
        rw [Slot.decl_succ]
        change erase (s (Slot.decl j)) = erase (r (Slot.decl j))
        rw [hs j,hr j]

theorem eraseIntroContract (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hp : p ∈ B.methods.zipIdx) (hi : I ∈ B.intros)
    (ht : template (catalog ds) B p.1.result I = some t)
    (hy : ys.map Prod.fst = introGrades B) :
    erase (introContract B p.2 I t (ys.map eraseArg)) =
      erase (introContract B p.2 I t ys) := by
  exact eraseTemplate (template_demand ok hb (List.fst_mem_of_mem_zipIdx hp) hi ht)
    (Subst.preserves_ofLocals _ _) (Subst.preserves_ofLocals _ _)
    (eraseCallback B I ys) (eraseOffer (List.snd_lt_of_mem_zipIdx hp) hy)

end Linea.Core.Mixed.Runtime
