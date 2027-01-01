import Linea.Core.Mixed.MarkedBase

/-! Three ways to obtain the indexed candidate needed by a marked map.
The index domain stays fixed at each stage of an intersection. -/
namespace Linea.Core.Mixed.Marked
variable {d n : Nat} {ds : Program d} {I : Indices d n}
  {M : Ordinary ds} {R : Term (d+n)}

theorem goodFull
    (formed : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ i, I r i →
      M.Form (atIndex (R.rename r) i)) : Good ds I (full M R) := by
  refine ⟨fun r hr i hi => M.cand (formed r hr i hi), ?_, ?_⟩
  · intro m r _ i j _ _ h
    funext x
    exact propext ⟨fun hx => M.conv hx (.app .zero (.refl _) h),
      fun hx => M.conv hx (.app .zero (.refl _) h.symm)⟩
  · intro m l r s _ hs i _ x hx
    have p := M.rename hs hx
    cases i <;> simp only [full, atIndex, Option.map, Term.rename, Term.rename_rename,
      Function.comp_def] at p ⊢ <;> exact p

theorem goodSN : Good ds I (fun _ _ => StronglyNormalizing ds) :=
  ⟨fun _ _ _ _ => snCandidate, fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ hs _ _ _ hx => hs.sn hx⟩

theorem goodInter {Y : Nat → FamilyAt d n} (good : ∀ l, Good ds I (Y l)) :
    Good ds I (inter Y) := by
  refine ⟨?_, ?_, fun r s hr hs i hi x hx l => (good l).rename r s hr hs i hi x (hx l)⟩
  · intro m r hr i hi
    have c := fun l => (good l).cand r hr i hi
    exact ⟨fun hx => (c 0).sn (hx 0),
      fun hx path l => (c l).down (hx l) path,
      fun safe ih l => (c l).expand safe fun y s => ih y s l⟩
  · intro m r hr i j hi hj e
    funext x
    exact propext (forall_congr' fun l => iff_of_eq (congrFun
      ((good l).conv r hr i j hi hj e) x))

end Linea.Core.Mixed.Marked
