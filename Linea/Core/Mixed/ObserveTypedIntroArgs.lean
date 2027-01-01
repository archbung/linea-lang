import Linea.Core.Mixed.ObserveTypedSpine
import Linea.Core.Mixed.ReceiverInject

namespace Linea.Core.Mixed.Observation
open Dispatch
variable {d n k : Nat} {b : Bool} {B : Receiver d}
  {ps fs : Args (d+n)} {S x : Term (d+n)}

def extend (s : Subst (d+k) (d+n)) : {b : Bool} → Index d b n →
    Subst (d+depth k b) (d+n)
  | _, .none => s
  | _, .atTerm z => Slot.cons z s

theorem extended (i : Index d b n) (hp : ps.map Prod.fst = List.replicate k .zero) :
    parameters (d := d) (depth k b) (ps ++ suffix i) = extend (parameters k ps) i := by
  cases i with
  | none => rw [suffix,List.append_nil]; rfl
  | atTerm z =>
    change parameters (k+1) (ps ++ [(.zero,z)]) = Slot.cons z (parameters k ps)
    have len : ps.length = k := by simpa using congrArg List.length hp
    funext j
    cases j using Fin.cases with
    | zero =>
      change parameters (k+1) (ps ++ [(.zero,z)]) (Slot.loc 0) = z
      simp only [parameters,Subst.ofLocals_loc,Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,arg]
      rw [List.getElem?_append_right (by omega),len,Nat.sub_self]
      rfl
    | succ j =>
      cases j using Slot.cases (d := d) (n := k) with
      | g j =>
        rw [Slot.cons_succ,← Slot.decl_succ,fixed _ j,fixed _ j]
      | l j =>
        rw [Slot.cons_succ]
        change parameters (k+1) _ (Slot.loc j.succ) = _
        simp only [parameters,Subst.ofLocals_loc,Fin.val_succ,Nat.add_sub_cancel,arg]
        rw [List.getElem?_append_left (by omega),show k - (j.val+1) = k-1-j.val by omega]

theorem extended_fixed {s : Subst (d+k) (d+n)} (hs : Fixed s) (i : Index d b n) :
    Fixed (extend s i) := by
  cases i with
  | none => exact hs
  | atTerm z =>
    intro j
    change Slot.cons z s (Slot.decl (n := k+1) j) = _
    rw [Slot.decl_succ,Slot.cons_succ,hs j]

theorem introArgs (I : Intro d) {j : Nat} (i : Index d B.index.isSome n)
    (hp : ps.map Prod.fst = List.replicate B.arity .zero)
    (hf : fs.map Prod.fst = List.replicate B.methods.length .many) (hj : j < B.methods.length)
    (S x : Term (d+n)) :
    let ys := ps ++ [(.zero,S)] ++ fs ++ suffix i ++ [(.one,x)]
    ys.take B.arity = ps ∧ currentIndex B ys = suffix i ∧ arg ys B.arity = S ∧
    callback B I ys = applyArgs I.key.term (ps ++ [(.zero,S)] ++ fs) ∧
    offer B j ys = .app .one (applyArgs (arg fs j) (suffix i)) x := by
  intro ys
  have lp : ps.length = B.arity := by simpa using congrArg List.length hp
  have lf : fs.length = B.methods.length := by simpa using congrArg List.length hf
  let pre := ps ++ [(Grade.zero,S)]
  let all := pre ++ fs
  have lpre : pre.length = B.arity+1 := by simp [pre,lp]
  have la : all.length = B.arity+1+B.methods.length := by simp [all,lpre,lf]
  have eq : ys = all ++ (suffix i ++ [(.one,x)]) := List.append_assoc _ _ _
  have take {k : Nat} (a b : Args (d+n)) (l : a.length = k) : (a ++ b).take k = a := by
    rw [← l,List.take_left]
  have first : ys = ps ++ ([(.zero,S)] ++ (fs ++ (suffix i ++ [(.one,x)]))) := by
    simp only [ys,List.append_assoc]
  have idx : currentIndex B ys = suffix i := by
    rw [currentIndex,eq,← la]
    generalize B.index.isSome = b at i
    cases i with
    | none => rfl
    | atTerm z =>
      rw [← Nat.add_zero all.length,arg_after]
      rfl
  refine ⟨by rw [first]; exact take _ _ lp,idx,?_,?_,?_⟩
  · rw [first,arg,List.getElem?_append_right (by omega),lp,Nat.sub_self]
    rfl
  · rw [callback,eq]
    exact congrArg (applyArgs _) (take _ _ la)
  have f : arg ys (B.arity+1+j) = arg fs j := by
    rw [eq,show all = pre ++ fs from rfl,List.append_assoc,← lpre,arg_after,arg,
      List.getElem?_append_left (by omega)]
    rfl
  have last : arg ys (depth (B.arity+1+B.methods.length) B.index.isSome) = x := by
    rw [eq,← la]
    generalize B.index.isSome = b at i
    cases i with
    | none =>
      change arg (all ++ _) (all.length+0) = x
      rw [arg_after]
      rfl
    | atTerm z =>
      change arg (all ++ _) (all.length+1) = x
      rw [arg_after]
      rfl
  rw [offer,f,idx,last]

end Linea.Core.Mixed.Observation
