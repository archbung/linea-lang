import Linea.Core.Mixed.NormCoverMethods
import Linea.Core.Mixed.NormCoverCompare

/-! Uniqueness at each depth uses ordinary subgraphs only for fixed
domains. For a marked successor the induction hypothesis applies at
its actual index, possibly after requests, fields and replies. -/
namespace Linea.Core.Mixed.Marked
variable {d k n m : Nat} {ds : Library d} {M N : Ordinary (program ds)}
  {B : Receiver d} {p q : Subst (d+B.arity) (d+n)} {I J : Indices d n}
  {R S : Rel d} {i j : Option (Term (d+n))}

private theorem methodRelated {s t : Subst (d+k) (d+n)} (b : Bool)
    (e : Related ds s t) (ij : IndexConv ds i j) :
    Related ds (methodSubstAt (d := d) b s i) (methodSubstAt (d := d) b t j) := by
  cases b with
  | false => exact e
  | true =>
    apply e.push
    cases i <;> cases j <;> simp only [IndexConv] at ij
    all_goals first | exact ij | exact .refl _ | contradiction

private theorem indexRename {r : Ren (d+n) (d+m)} (hr : LocalRen r) (ij : IndexConv ds i j) :
    IndexConv ds (i.map (Term.rename r)) (j.map (Term.rename r)) := by
  cases i <;> cases j <;> simp only [IndexConv, Option.map] at ij ⊢
  all_goals first | exact ij.rename hr.fixed | trivial

theorem cutAgreement (h : AllMethods M B p I R) (g : AllMethods N B q J S)
    (agree : CoverAgreement ds R S) (e : Related ds p q) (l : Nat) :
    SuccessorAgreement ds I J (cut M B p l) (cut N B q l) := by
  induction l generalizing n with
  | zero => intro m r hr i j hi hj ij; rfl
  | succ l ih =>
    have prev : SuccessorAgreement ds I J (cut M B p l) (cut N B q l) := ih h g e
    have self {k : Nat} {s t : Subst (d+B.arity) (d+k)} {U V : Indices d k}
        (a : AllMethods M B s U R) (b : AllMethods N B t V S)
        (eq : Related ds s t) (smaller : SuccessorAgreement ds U V (cut M B s l) (cut N B t l))
        {x y} (hx : U id x) (hy : V id y) (xy : IndexConv ds x y) :
        cut M B s (l+1) id x = cut N B t (l+1) id y := by
      apply cut_congr
      intro u r hr c hc
      have rel : Related ds (fun k => (s k).rename r) (fun k => (t k).rename r) :=
        fun k => (eq k).rename hr.fixed
      exact resultAgreement (a.methods r hr _ (a.rename id r LocalRen.id hr x hx) c hc)
        (b.methods r hr _ (b.rename id r LocalRen.id hr y hy) c hc)
        agree (smaller.move hr) (methodRelated _ rel (indexRename hr xy))
        ((eq.sub B.head).rename hr.fixed)
    intro m r hr x y hx hy xy
    have smaller : SuccessorAgreement ds (Indices.move I r) (Indices.move J r)
        (FamilyAt.move (cut M B p l) r) (FamilyAt.move (cut N B q l) r) := prev.move hr
    rw [cut_move, cut_move] at smaller
    have eq : Related ds (fun k => (p k).rename r) (fun k => (q k).rename r) :=
      fun k => (e k).rename hr.fixed
    have out := self (h.move hr) (g.move hr) eq smaller hx hy xy
    simp only [← cut_move] at out
    exact out

theorem receiverUnique (h : AllMethods M B p I R) (g : AllMethods N B q J S)
    (agree : ∀ {m} {a b : Term (d+m)} {U V}, R a U → S b V → Conv (program ds) a b → U = V)
    (e : Related ds p q) (hi : I id i) (hj : J id j) (ij : IndexConv ds i j) :
    receiver M B p id i = receiver N B q id j := by
  funext x
  apply propext
  have each (l : Nat) := cutAgreement h g agree e l id LocalRen.id i j hi hj ij
  exact ⟨fun hx l => Eq.mp (congrFun (each l) x) (hx l),
    fun hx l => Eq.mp (congrFun (each l) x).symm (hx l)⟩

end Linea.Core.Mixed.Marked
