import Linea.Core.Mixed.ErasedRootArm

/-! `eraseMatch` keeps the selected code and arm on both masked spines.
`liveMatchLift` recovers that same pair on the source by reading its
declaration levels and grades. No equality of erased parameters enters
either argument. -/
namespace Linea.Core.Mixed.Runtime
open Dispatch (Args applyArgs head view view_args from_view)
open Linea.Core.Runtime (erase eraseArg eraseArg_grades eraseApplyArgs again viewEraseInv)

variable {d n : Nat} {ds : Library d} {r : Code d} {c : Arm d}
  {xs ys : Args (d+n)} {f x y : Term (d+n)} {q : Grade}

private theorem patch_live (ds : Library d) (live : r.grade ≠ .zero) :
    patch ds (erase (call r c xs ys)) =
      call r c (xs.map eraseArg) (ys.map eraseArg) := by
  rw [call,erase,eraseApplyArgs,eraseApplyArgs,call]
  cases e : r.grade with
  | zero => contradiction
  | one | many => rfl

/-- The patched redex has the original heads. Applying its arm agrees
after erasure, even when the spines are open and have no payment. -/
theorem eraseMatch (ok : admit ds = true) (m : Match (program ds) r c xs ys) :
    patch ds (erase (call r c xs ys)) = call r c (xs.map eraseArg) (ys.map eraseArg) ∧
    erase (c.run (xs.map eraseArg) (ys.map eraseArg)) = erase (c.run xs ys) := by
  have load := loaded ok
  obtain ⟨b,hb,rs,hr,mem⟩ := compiled_from (generated load) (List.mem_of_find?_eq_some m.elim)
  cases b with
  | data a =>
    rw [compileBlock] at hr
    cases hr
    obtain ⟨rule,hu,rfl⟩ := List.mem_map.mp mem
    have arm : c ∈ rule.owner.ctors.map (dataArm rule) := List.mem_of_find?_eq_some m.ctor
    obtain ⟨ctor,hc,rfl⟩ := List.mem_map.mp arm
    refine ⟨patch_data ok hb hu hc m,?_⟩
    rw [run_dataArm rule ctor _ _ ((eraseArg_grades xs).trans m.methods)
      ((eraseArg_grades ys).trans m.fields),run_dataArm rule ctor xs ys m.methods m.fields]
    exact Core.Runtime.eraseContract (dataMatch load hb hu hc m.methods m.fields)
  | codata B =>
    rw [compileBlock] at hr
    have hit := List.mem_map_of_mem (f := some) mem
    rw [mapM_keys _ some (fun _ _ eq => eq.symm) hr] at hit
    obtain ⟨p,hp,compiled⟩ := List.mem_map.mp hit
    have props : r.grade = p.1.grade ∧ r.grades = observerGrades B := by
      unfold compileMethod at compiled
      obtain ⟨arms,_,eq⟩ := Option.bind_eq_some_iff.mp compiled
      cases eq
      exact ⟨rfl,rfl⟩
    have live : r.grade ≠ .zero := by
      have formed := (receiver_formed load hb).1
      simp only [receiverOK,Bool.and_eq_true,List.all_eq_true] at formed
      have h := (formed.2 _ (List.fst_mem_of_mem_zipIdx hp)).1
      rw [props.1]
      intro eq
      rw [eq] at h
      contradiction
    refine ⟨patch_live ds live,?_⟩
    have hx := m.methods.trans props.2
    have hx' := (eraseArg_grades xs).trans hx
    rcases observe_method compiled m with ⟨rfl,_⟩ | ⟨i,t,hi,ht,rfl,_⟩
    · rw [run_rollArm B p.2 _ _ hx' ((eraseArg_grades ys).trans m.fields),
        run_rollArm B p.2 xs ys hx m.fields,
        eraseRollArg (B := B) (List.snd_lt_of_mem_zipIdx hp) m.fields,again]
    · rw [run_introArm B p.2 i t _ _ hx' ((eraseArg_grades ys).trans m.fields),
        run_introArm B p.2 i t xs ys hx m.fields]
      exact eraseIntroContract load hb hp hi ht m.fields

theorem forwardRoot (ok : admit ds = true) (h : Mixed.step (program ds) x = some y) :
    root ds (erase x) = some (erase y) := by
  obtain ⟨r,c,xs,ys,m,rfl,rfl⟩ := parts h
  have masked : Match (program ds) r c (xs.map eraseArg) (ys.map eraseArg) :=
    ⟨m.elim,m.ctor,(eraseArg_grades xs).trans m.methods,(eraseArg_grades ys).trans m.fields⟩
  obtain ⟨restore,compute⟩ := eraseMatch ok m
  rw [root,restore,masked.step,Option.map_some,compute]

/-- A live match on the erased source has the same observer or
eliminator and the same producer in the original term. -/
theorem liveMatchLift (live : q ≠ .zero) (m : Match (program ds) r c xs ys)
    (e : patch ds (erase (.app q f x)) = call r c xs ys) :
    ∃ us vs, Match (program ds) r c us vs ∧ Term.app q f x = call r c us vs := by
  have same : patch ds (erase (.app q f x)) = .app q (erase f) (erase x) := by
    cases q <;> first | rfl | contradiction
  rw [same,call] at e
  obtain ⟨eq,hf,hx⟩ := Term.app.inj e
  obtain ⟨us,vf,gf⟩ := viewEraseInv (j := r.key) (xs := xs) (f := f)
    (by rw [hf,view_args,List.append_nil])
  obtain ⟨vs,vx,gx⟩ := viewEraseInv (j := c.key) (xs := ys) (f := x)
    (by rw [hx,view_args,List.append_nil])
  refine ⟨us,vs,⟨m.elim,m.ctor,gf.trans m.methods,gx.trans m.fields⟩,?_⟩
  change Term.app q (applyArgs f []) (applyArgs x []) = _
  rw [from_view vf,from_view vx,eq]
  rfl

theorem liveRootLift (ok : admit ds = true) (live : q ≠ .zero)
    (e : root ds (erase (.app q f x)) = some y) :
    ∃ t, Step (program ds) (.app q f x) t ∧ erase t = y := by
  obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨r,c,xs,ys,m,callEq,_⟩ := parts h
  obtain ⟨us,vs,source,eq⟩ := liveMatchLift live m callEq
  rw [eq] at e ⊢
  exact ⟨_,.root source.step,Option.some.inj ((forwardRoot ok source.step).symm.trans e)⟩

end Linea.Core.Mixed.Runtime
