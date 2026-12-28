import Linea.Core.Support
import Linea.Core.Confluence

/-! Conservative extension inside a common allocation. A prefix may be
interpreted before the remaining slots acquire their computation rules. -/
namespace Linea.Core
open Dispatch
variable {d n : Nat} {ds es : Library d} {x y : Term (d+n)} {p : Fin d → Prop}

def StronglyNormalizing (ds : Library d) (x : Term (d+n)) :=
  Acc (fun y x => Step ds x y) x

theorem Step.append (es : Library d) (h : Step ds x y) : Step (ds ++ es) x y := by
  induction h with
  | root e =>
    obtain ⟨D,c,xs,ys,m,rfl,rfl⟩ := parts e
    have eq : find (ds ++ es) D.elim.level = some D := by
      change (ds ++ es).find? _ = _
      rw [List.find?_append]
      have a := m.elim
      unfold find at a
      rw [a]; rfl
    exact .root (Match.step { m with elim := eq })
  | beta => exact .beta
  | piL _ ih => exact .piL ih
  | piR _ ih => exact .piR ih
  | lamL _ ih => exact .lamL ih
  | lamR _ ih => exact .lamR ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

theorem Conv.append (es : Library d) (h : Conv ds x y) : Conv (ds ++ es) x y := by
  induction h with
  | red e => exact .red (e.append es)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

/-- Include all prefix levels. Other levels may occur if no new
eliminator acts on them. -/
structure Support (ds es : Library d) (p : Fin d → Prop) : Prop where
  covers : ∀ j : Fin d, j.val ∈ ds.flatMap keys → p j
  skips : ∀ j, p j → find es j = none

namespace Support

theorem separated (ok : (ds ++ es).load = true) :
    Support ds es (fun j => j.val ∈ ds.flatMap keys) := by
  refine ⟨fun _ h => h,?_⟩
  have nd := nodup ok
  rw [List.flatMap_append,List.nodup_append] at nd
  intro j h
  apply List.find?_eq_none.mpr
  intro D hd e
  have m : D.elim.level.val ∈ es.flatMap keys :=
    List.mem_flatMap.mpr ⟨_,hd,by simp [layout]⟩
  exact nd.2.2 _ h _ m (Nat.eq_of_beq_eq_true e).symm

theorem earlier_mem (ok : (ds ++ es).load = true) {D} (hd : D ∈ ds)
    {i : Fin d} (lt : i.val < D.key.level.val) : i.val ∈ ds.flatMap keys := by
  have sub : ds.flatMap keys <+: List.range d := by
    refine ⟨es.flatMap keys,?_⟩
    rw [← List.flatMap_append,← (Library.layout ok).1]
    unfold Library.entries keys
    rw [List.map_flatMap]
  have h := List.prefix_iff_eq_take.mp sub
  rw [List.take_range] at h
  have m : D.key.level.val ∈ ds.flatMap keys :=
    List.mem_flatMap.mpr ⟨_,hd,by simp [layout]⟩
  rw [h,List.mem_range] at m ⊢
  exact Nat.lt_trans lt m

theorem root (K : Support ds es p) (ok : (ds ++ es).admit = true)
    (u : Uses p x) (e : step (ds ++ es) x = some y) : step ds x = some y ∧ Uses p y := by
  obtain ⟨D,c,xs,ys,m,rfl,rfl⟩ := parts e
  obtain ⟨a,b⟩ := Uses.app.mp u
  obtain ⟨he,hx⟩ := Uses.args.mp a
  have hy := (Uses.args.mp b).2
  have old : find ds D.elim.level = some D := by
    have eq := m.elim
    unfold find at eq
    rw [List.find?_append] at eq
    change (find ds _).or (find es _) = _ at eq
    rwa [K.skips _ (Uses.decl.mp he),Option.or_none] at eq
  have hd := List.mem_of_find?_eq_some old
  have ha := (Library.constraints ok (List.mem_append_left es hd)).1
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).2 c (List.mem_of_find?_eq_some m.ctor)
  refine ⟨Match.step {m with elim := old},?_⟩
  unfold contract
  apply Uses.supply D _ h (Uses.args.mpr ⟨he,fun _ l => hx _ (List.mem_of_mem_take l)⟩)
    (Uses.arg hx _) _ (fun _ l => hy _ (List.mem_of_mem_drop l))
  intro i hi
  cases i using Slot.cases (d := d) with
  | l i =>
    rw [parameters,Subst.ofLocals_loc]
    exact Uses.arg hy _
  | g i =>
    rw [earlier,Slot.split_decl] at hi
    rw [parameters,Subst.ofLocals,Slot.split_decl]
    exact Uses.decl.mpr (K.covers i (earlier_mem (Library.loaded ok) hd (of_decide_eq_true hi)))

theorem restrict (K : Support ds es p) (ok : (ds ++ es).admit = true)
    (u : Uses p x) (e : Step (ds ++ es) x y) : Step ds x y ∧ Uses p y := by
  induction e with
  | root h =>
    obtain ⟨r,v⟩ := K.root ok u h
    exact ⟨.root r,v⟩
  | beta =>
    refine ⟨.beta,Within.subst u.1.2 ?_⟩
    intro i
    cases i using Fin.cases
    · exact fun _ => u.2
    · exact fun e => e
  | piL _ ih | lamL _ ih | appL _ ih =>
    obtain ⟨r,v⟩ := ih u.1
    exact ⟨by first | exact .piL r | exact .lamL r | exact .appL r, v,u.2⟩
  | piR _ ih | lamR _ ih =>
    have b := u.2
    rw [← Uses.push] at b
    obtain ⟨r,v⟩ := ih b
    rw [Uses,Uses.push] at v
    exact ⟨by first | exact .piR r | exact .lamR r,u.1,v⟩
  | appR _ ih =>
    obtain ⟨r,v⟩ := ih u.2
    exact ⟨.appR r,u.1,v⟩

theorem path (K : Support ds es p) (ok : (ds ++ es).admit = true)
    (u : Uses p x) (e : Steps (ds ++ es) x y) : Steps ds x y ∧ Uses p y := by
  induction e with
  | nil => exact ⟨.nil,u⟩
  | snoc _ r ih =>
    obtain ⟨g,v⟩ := K.restrict ok ih.2 r
    exact ⟨ih.1.snoc g,v⟩

/-- Expansions can introduce fresh names. Join first so both paths
start at supported terms and need only forward reduction. -/
theorem conservative (K : Support ds es p) (ok : (ds ++ es).admit = true)
    (a : Uses p x) (b : Uses p y) : Conv (ds ++ es) x y ↔ Conv ds x y := by
  refine ⟨?_,Conv.append es⟩
  intro e
  obtain ⟨_,l,r⟩ := e.join (Library.loaded ok)
  exact (K.path ok a l).1.conv.trans (K.path ok b r).1.conv.symm

theorem no_new_elim (ok : (ds ++ es).admit = true)
    (a : Uses (fun i => find es i = none) x) (b : Uses (fun i => find es i = none) y) :
    Conv (ds ++ es) x y ↔ Conv ds x y :=
  conservative ⟨(separated (Library.loaded ok)).skips,fun _ h => h⟩ ok a b

theorem sn_iff (K : Support ds es p) (ok : (ds ++ es).admit = true) (a : Uses p x) :
    StronglyNormalizing (ds ++ es) x ↔ StronglyNormalizing ds x := by
  unfold StronglyNormalizing
  constructor
  · clear a
    intro sn
    induction sn with
    | intro x _ ih => exact Acc.intro _ (fun y e => ih y (Step.append es e))
  · intro sn
    induction sn with
    | intro x _ ih =>
      apply Acc.intro
      intro y e
      obtain ⟨r,u⟩ := K.restrict ok a e
      exact ih y r u

end Support
end Linea.Core
