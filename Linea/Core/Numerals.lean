import Linea.Core.TotalEvaluation

/-! Reading closed unary naturals. The family may occur anywhere in the
table. Constructor levels are converted to variable indices before decoding. -/
namespace Linea.Core.Checker

/-- A nullary zero and a successor with one linear recursive child. -/
structure NatShape (d : Nat) where
  typeKey : Key d
  zero : Key d
  succ : Key d
  elim : Key d × ElimMode
  additional : List (Key d × ElimMode) := []
  universeLevel : Nat := 0

namespace NatShape
variable {d : Nat} (N : NatShape d) {ds : Library d} {t : Term d}

def family : Family d :=
  ⟨N.typeKey, 0, .nil, none, N.universeLevel,
    [⟨N.zero, .result .none⟩, ⟨N.succ, .child .one .none (.result .none)⟩],
    N.elim.1, N.elim.2, N.additional⟩

abbrev typeTerm : Term d := N.typeKey.term (n := 0)
abbrev z : Fin d := Slot.decl (n := 0) N.zero.level
abbrev s : Fin d := Slot.decl (n := 0) N.succ.level

/-- The domain of the declared successor survives conversion. -/
theorem predecessor (load : ds.load = true) (mem : N.family ∈ ds)
    (h : Typing ds .empty (.app .one (.var N.s) t) N.typeTerm) :
    Typing ds .empty t N.typeTerm := by
  have row : (N.succ, Term.pi .one N.typeTerm N.typeTerm.weaken) ∈ ds.entries :=
    List.mem_flatMap.mpr ⟨N.family,mem,.tail _ (.tail _ (.head _))⟩
  obtain ⟨_,_,fn,arg,_⟩ := h.app_inv
  have eq := fn.var_inv
  change Conv ds (n := 0) (ds.signature.types (Slot.decl (n := 0) N.succ.level)) _ at eq
  rw [Library.entry load row] at eq
  have valid : Valid ds .empty := trivial
  obtain ⟨_,sorted⟩ := h.regular (valid.formed load)
  exact .conv arg sorted (eq.pi_inj load).2.1.symm

/-- Constructor shape gives the outer grade. Inversion at the actual
successor slot recovers the predecessor type through conversion. -/
theorem natural (load : ds.load = true) (mem : N.family ∈ ds)
    (ty : Typing ds .empty t N.typeTerm) (nf : Normal ds (n := 0) t) :
    ∃ k, t = numeral N.z N.s k := by
  generalize eq : sizeOf t = k
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    obtain ⟨c,hc,xs,rfl,gr⟩ := canonical (us := []) load mem ty nf
    rcases List.mem_cons.mp hc with rfl | hc
    · change xs.map Prod.fst = [] at gr
      cases List.map_eq_nil_iff.mp gr
      exact ⟨0,rfl⟩
    · cases List.mem_singleton.mp hc
      change xs.map Prod.fst = [.one] at gr
      rcases xs with _ | ⟨⟨q,x⟩,_|_⟩ <;> simp at gr
      subst q
      change sizeOf (Term.app .one (.var N.s) x) = k at eq
      have lt : sizeOf x < k := by rw [← eq]; simp; omega
      obtain ⟨j,e⟩ := ih _ lt (N.predecessor load mem ty) (fun ⦃_⦄ r => nf (.appR r)) rfl
      exact ⟨j+1,congrArg (Term.app .one (.var N.s)) e⟩

/-- Check the closed source at Nat with the empty budget and decode its
normal form. The membership premise of `succeeds` fixes the intended slots. -/
def run (ds : Library d) (t : Term d) : Option Nat :=
  (runTotal ds .empty t N.typeTerm Budget.empty).bind fun r => readNat N.z N.s r.value

theorem run_iff (ds : Library d) (k : Nat) :
    N.run ds t = some k ↔ Judgment ds .empty t N.typeTerm Budget.empty ∧
      Steps ds (n := 0) t (numeral N.z N.s k) ∧ Normal ds (n := 0) (numeral N.z N.s k) := by
  constructor
  · intro e
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp e
    exact ⟨runTotal_some_iff.mp ⟨r,hr⟩,(r.number h).1,(r.number h).2.1⟩
  · rintro ⟨ok,path,nf⟩
    rw [run,runTotal_eq_some ok,Option.bind_some,← (evaluateTotal ok).uniqueValue path nf]
    exact readNumeral ..

theorem succeeds (mem : N.family ∈ ds) :
    (∃ k, N.run ds t = some k) ↔ Judgment ds .empty t N.typeTerm Budget.empty := by
  refine ⟨fun ⟨k,h⟩ => ((N.run_iff ds k).mp h).1, ?_⟩
  intro ok
  let r := evaluateTotal ok
  obtain ⟨k,eq⟩ := N.natural (Library.loaded ok.1) mem r.checked.2.2.1 r.normal
  exact ⟨k,(N.run_iff ds k).mpr ⟨ok,eq ▸ r.path,eq ▸ r.normal⟩⟩

end NatShape
end Linea.Core.Checker
