import Linea.Core.Mixed.TotalEvaluation

/-! Reading closed unary naturals. The family may occur anywhere in the
table. Constructor levels are converted to variable indices before decoding. -/
namespace Linea.Core.Mixed.Checker

variable {d : Nat} {ds : Table d}

/-- Decode exactly the grade-one successor spine ending at zero.
The caller identifies the two constructor slots. -/
def readNat (z s : Fin d) : Term d → Option Nat
  | .var i => if i = z then some 0 else none
  | .app .one (.var i) x => if i = s then Nat.succ <$> readNat z s x else none
  | _ => none

def numeral (z s : Fin d) : Nat → Term d
  | 0 => .var z
  | k+1 => .app .one (.var s) (numeral z s k)

theorem readNumeral (z s : Fin d) (k : Nat) :
    readNat z s (numeral z s k) = some k := by
  induction k with
  | zero => simp [numeral, readNat]
  | succ k ih => simp [numeral, readNat, ih]

theorem readNat_sound {z s : Fin d} {x : Term d} {k : Nat}
    (h : readNat z s x = some k) : x = numeral z s k := by
  fun_induction readNat z s x generalizing k with
  | case1 => cases h; rfl
  | case3 _ _ _ _ ih =>
    obtain ⟨j,e,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ih e]
    rfl
  | _ => contradiction

/-- A reported number identifies the actual normal form. This needs
neither a totality assumption nor a claim that every answer decodes. -/
theorem Evaluation.number {z s : Fin d} {k : Nat} {l : Locals d 0}
    {t a : Term d} {u : Budget 0} (r : Evaluation ds l t a u)
    (h : readNat z s r.value = some k) :
    Steps (n := 0) (program ds) t (numeral z s k) ∧
      Marked.Normal (program ds) (n := 0) (numeral z s k) ∧
    Judgment ds l (numeral z s k) a u := by
  rw [← readNat_sound h]
  exact ⟨r.path,r.normal,r.checked⟩

/-- A nullary zero and a successor with one linear recursive child. -/
structure NatShape (d : Nat) where
  typeKey : Key d
  zero : Key d
  succ : Key d
  elim : Key d × ElimMode
  additional : List (Key d × ElimMode) := []
  universeLevel : Nat := 0

namespace NatShape
variable (N : NatShape d) {t : Term d}

def family : Family d :=
  ⟨N.typeKey, 0, .nil, none, N.universeLevel,
    [⟨N.zero, .result .none⟩, ⟨N.succ, .child .one .none (.result .none)⟩],
    N.elim.1, N.elim.2, N.additional⟩

abbrev typeTerm : Term d := N.typeKey.term (n := 0)
abbrev z : Fin d := Slot.decl (n := 0) N.zero.level
abbrev s : Fin d := Slot.decl (n := 0) N.succ.level

private theorem noChoice {D : Family d} (ok : load ds = true) (mem : Marked.Declared ds D)
    {c : D.Ctor} (hc : c ∈ D.ctors) : (signature ds).choice c.key.level = none := by
  obtain ⟨i,hi,rfl⟩ := mem
  exact choice_ctor (ordered ok) hi hc

theorem zeroChoice (ok : load ds = true) (mem : Marked.Declared ds N.family) :
    (signature ds).choice N.zero.level = none :=
  noChoice ok mem (c := ⟨N.zero, .result .none⟩) (.head _)

theorem succChoice (ok : load ds = true) (mem : Marked.Declared ds N.family) :
    (signature ds).choice N.succ.level = none :=
  noChoice ok mem (c := ⟨N.succ, .child .one .none (.result .none)⟩) (.tail _ (.head _))

/-- The domain of the declared successor survives conversion. -/
theorem predecessor (load : load ds = true) (mem : Marked.Declared ds N.family)
    (h : Typing ds .empty (.app .one (.var N.s) t) N.typeTerm) :
    Typing ds .empty t N.typeTerm := by
  have row : (N.succ, Term.pi .one N.typeTerm N.typeTerm.weaken) ∈ entries ds :=
    by
      obtain ⟨i,hi,e⟩ := mem
      apply List.mem_flatMap.mpr
      refine ⟨_,hi,?_⟩
      rw [Block.entries,e]
      exact .tail _ (.tail _ (.head _))
  obtain ⟨_,_,fn,arg,_⟩ := h.app_inv
  have eq := fn.var_inv
  change Conv (program ds) (n := 0) ((signature ds).types (Slot.decl (n := 0) N.succ.level)) _ at eq
  rw [entry (ordered load) row] at eq
  have valid : Valid ds .empty := trivial
  obtain ⟨_,sorted⟩ := h.regular (Ready.ofValid valid load).valid
  exact .conv arg sorted (eq.pi_inj (disjoint load)).2.1.symm

/-- Constructor shape gives the outer grade. Inversion at the actual
successor slot recovers the predecessor type through conversion. -/
theorem natural (load : load ds = true) (mem : Marked.Declared ds N.family)
    (ty : Typing ds .empty t N.typeTerm) (nf : Marked.Normal (program ds) (n := 0) t) :
    ∃ k, t = numeral N.z N.s k := by
  generalize eq : sizeOf t = k
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    have value := ((Canonical.classify load ty rfl HEq.rfl nf).output (xs := []) load
      (mem.family load)).value load mem
    obtain ⟨c,hc,xs,rfl,gr⟩ := value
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
def run (ds : Table d) (t : Term d) : Option Nat :=
  (runTotal ds .empty t N.typeTerm Budget.empty).bind fun r => readNat N.z N.s r.value

theorem run_iff (ds : Table d) (k : Nat) :
    N.run ds t = some k ↔ Judgment ds .empty t N.typeTerm Budget.empty ∧
      Steps (program ds) (n := 0) t (numeral N.z N.s k) ∧
      Marked.Normal (program ds) (n := 0) (numeral N.z N.s k) := by
  constructor
  · intro e
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp e
    exact ⟨runTotal_some_iff.mp ⟨r,hr⟩,(r.number h).1,(r.number h).2.1⟩
  · rintro ⟨ok,path,nf⟩
    rw [run,runTotal_eq_some ok,Option.bind_some,← (evaluateTotal ok).uniqueValue path nf]
    exact readNumeral ..

theorem succeeds (mem : Marked.Declared ds N.family) :
    (∃ k, N.run ds t = some k) ↔ Judgment ds .empty t N.typeTerm Budget.empty := by
  refine ⟨fun ⟨k,h⟩ => ((N.run_iff ds k).mp h).1, ?_⟩
  intro ok
  let r := evaluateTotal ok
  obtain ⟨k,eq⟩ := N.natural (loaded ok.admitted) mem r.checked.checks.typed r.normal
  exact ⟨k,(N.run_iff ds k).mpr ⟨ok,eq ▸ r.path,eq ▸ r.normal⟩⟩

end NatShape
end Linea.Core.Mixed.Checker
