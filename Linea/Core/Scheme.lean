import Linea.Core.Template
import Linea.Core.LevelFacts
import Linea.Core.Checker

/-! A uniform declaration check. The slot layout is fixed within a branch.
A pair of answer levels can share one grade if they are provably apart.
Branch equalities justify constructor levels, and disequalities
can distinguish eliminators at one scrutiny grade. -/
namespace Linea.Core.Scheme
open Specialize
variable {p n d : Nat}

abbrev Apart (p : Nat) := List (Level p × Level p)
def Valid (xs : Apart p) (ρ : Val p) :=
  ∀ pair ∈ xs, pair.1.eval ρ ≠ pair.2.eval ρ

def apart (xs : Apart p) (u v : Level p) :=
  u.succ.le v || v.succ.le u || decide ((u,v) ∈ xs) || decide ((v,u) ∈ xs)

theorem apart_sound {xs : Apart p} {ρ : Val p} (h : Valid xs ρ) {u v : Level p}
    (a : apart xs u v = true) : u.eval ρ ≠ v.eval ρ := by
  simp only [apart,Bool.or_eq_true,Level.le_iff,decide_eq_true_iff] at a
  rcases a with ((a|a)|a)|a
  · have lt := a ρ
    rw [Level.eval] at lt
    omega
  · have lt := a ρ
    rw [Level.eval] at lt
    omega
  · exact h _ a
  · exact Ne.symm (h _ a)

def modes (L : Labels p) (xs : Apart p) (D : Family d) :=
  decide (D.rules.Pairwise fun r s => r.scrut ≠ s.scrut ∨
    apart xs (L r.scheme.resultLevel) (L s.scheme.resultLevel) = true)

theorem modes_sound {L : Labels p} {xs : Apart p} {ρ : Val p} (h : Valid xs ρ)
    {D : Family d} (ok : modes L xs D = true) :
    (family (assign L ρ) D).modesOK = true := by
  rw [Family.modesOK,decide_eq_true_iff,rules,List.nodup_iff_pairwise_ne,
    List.pairwise_map,List.pairwise_map]
  apply List.Pairwise.imp _ (of_decide_eq_true ok)
  intro r s a e
  rcases a with a|a
  · exact a (congrArg Prod.fst e)
  · have eq := congrArg Prod.snd e
    simp only [scheme,resultLevel] at eq
    exact apart_sound h a eq

def rowsOK (L : Labels p) (Γ : Context d) (i : Fin d) :=
  Literal.inScope (earlier (k := 0) i.rev) (Γ i) &&
    match Expr.infer (fun j => Expr.read L (Γ j)) (Expr.read L (Γ i)) with
    | some (.univ _) => true
    | _ => false

def smallOK (L : Labels p) (Γ : Context d) (D : Family d) (es : Equalities p := []) :=
  D.ctors.all fun c =>
    match Expr.infer (fun i => Expr.read L (D.params.context Γ i))
        (Expr.read L (D.constructorBody c)) with
    | some (.univ u) => es.equal u (L D.universeLevel)
    | _ => false

def admit (L : Labels p) (xs : Apart p) (ds : Library d) (es : Equalities p := []) :=
  ds.allocated && decide (∀ i, rowsOK L ds.types i = true) &&
  ds.all fun D => D.annotations && D.erasedOK && smallOK L ds.types D es && modes L xs D

theorem inferred {L : Labels p} (ρ : Val p) {Γ : Context n} {t : Term n} {u : Level p}
    (e : Expr.infer (fun i => Expr.read L (Γ i)) (Expr.read L t) = some (.univ u)) :
    Literal.infer (fun i => (Γ i).levels (assign L ρ)) (t.levels (assign L ρ)) =
      some (.univ (u.eval ρ)) := by
  have ctx : Expr.context ρ (fun i => Expr.read L (Γ i)) =
      fun i => (Γ i).levels (assign L ρ) := funext fun _ => Expr.at_read _ _ _
  simpa only [ctx,Expr.at_read,Expr.atLevels] using Expr.infer_sound ρ e

/-- Sorting depends only on the generated types, so the same check
works for tables that also contain receiver operations. -/
theorem rowsOK_sound {L : Labels p} (ρ : Val p) {Γ : Context d} {i : Fin d}
    (ok : rowsOK L Γ i = true) :
    Library.sorted (fun j => (Γ j).levels (assign L ρ)) i = true := by
  rw [rowsOK,Bool.and_eq_true] at ok
  rw [Library.sorted,Bool.and_eq_true,scope]
  refine ⟨ok.1,?_⟩
  have e := ok.2
  split at e <;> try contradiction
  rename_i u hu
  rw [inferred ρ hu]

theorem smallOK_sound {L : Labels p} {es : Equalities p} {ρ : Val p}
    (facts : es.Hold ρ) {Γ : Context d} {D : Family d}
    (ok : smallOK L Γ D es = true) :
    (family (assign L ρ) D).small (fun i => (Γ i).levels (assign L ρ)) = true := by
  rw [small]
  apply List.all_eq_true.mpr
  intro c hc
  have e := List.all_eq_true.mp ok c hc
  split at e <;> try contradiction
  rename_i u hu
  rw [inferred ρ hu,Equalities.equal_sound facts e]
  exact decide_eq_true rfl

theorem admitUnder {L : Labels p} {xs : Apart p} {es : Equalities p} {ρ : Val p}
    (facts : es.Hold ρ) (h : Valid xs ρ)
    {ds : Library d} (ok : admit L xs ds es = true) : (table (assign L ρ) ds).admit = true := by
  simp only [admit,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true] at ok
  obtain ⟨⟨alloc,sorted⟩,good⟩ := ok
  rw [Library.admit,Library.load,allocated,types _ alloc]
  simp only [Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true]
  refine ⟨⟨alloc,fun i => rowsOK_sound ρ (sorted i)⟩,?_⟩
  · intro E he
    obtain ⟨D,mem,rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨⟨ann,era⟩,sm⟩,m⟩ := good D mem
    rw [annotations,erased]
    exact ⟨⟨⟨ann,era⟩,smallOK_sound facts sm⟩,modes_sound h m⟩

theorem admit_sound {L : Labels p} {xs : Apart p} {ρ : Val p} (h : Valid xs ρ)
    {ds : Library d} (ok : admit L xs ds = true) : (table (assign L ρ) ds).admit = true :=
  admitUnder (es := []) (by intro _ m; cases m) h ok
end Linea.Core.Scheme
