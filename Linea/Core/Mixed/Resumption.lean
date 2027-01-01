import Linea.Core.Mixed.Scripts
import Linea.Core.Mixed.RuntimeExecution

/-! Agreement between finite source scripts and selective execution.
A legal event acts on the actual saved residual. The typed representative
supplies the protocol view, including any erased index. -/
namespace Linea.Core.Mixed.Runtime.Script
open Linea.Core.Runtime (erase)
variable {d : Nat} {ds : Library d} {E V : Type} {s : Strategy}
  {x y z : Cursor ds} {p : Protocol ds E V} {es fs : List E} {vs ws : List V}

/-- Read back a weak stop in a typed store as a closed cursor.
The machine term itself, before readback, retains its external slots. -/
theorem readback {n : Nat} {l : Locals d n} {t a b : Term (d+n)}
    {u : Budget n} {ρ : Store d n} {log : List (Fin n)}
    {ok : Checker.Judgment ds l t a u} {c : Closing ds l u ρ}
    (h : Outcome ok c s b log) :
    ∃ y : Cursor ds, y.type = a.subst (close ρ) ∧
      Steps (program ds) (n := 0) (t.subst (close ρ)) y.term ∧
      project ρ b = erase y.term ∧
      y.normal = (Cursor.mk _ _ (c.check ok)).normal := by
  obtain ⟨z,path,checked,proj,_⟩ := h.source
  let y : Cursor ds := ⟨z,_,checked⟩
  exact ⟨y,rfl,path,proj,(Cursor.normal_eq (x := ⟨_,_,c.check ok⟩) (y := y) rfl path).symm⟩

private theorem emptyClosing : Closing ds .empty Budget.empty Fin.elim0 :=
  Closing.ofLocals (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

private theorem emptySubst : close (d := d) (n := 0) Fin.elim0 = Term.var := by
  have h : Fixed (close (d := d) (n := 0) Fin.elim0) := Subst.preserves_ofLocals _ _
  funext i
  cases i using Slot.cases (d := d) (n := 0) with
  | l j => exact Fin.elim0 j
  | g k => exact h k

/-- The whole saved value is the actual machine stop, even if some
of its fields admit further compatible reductions. -/
structure Stops (s : Strategy) (x y : Cursor ds) : Prop where
  type_eq : x.type = y.type
  path : Steps (program ds) (n := 0) x.term y.term
  actual : (observeTotal s x.checked emptyClosing).1 = erase y.term
  stopped : tick ds s (n := 0) Fin.elim0 (erase y.term) = none

theorem Stops.normal (h : Stops s x y) : x.normal = y.normal :=
  Cursor.normal_eq h.type_eq h.path

theorem stop (safe : s ≠ .eagerArms) (x : Cursor ds) : ∃ y, Stops s x y := by
  have h := observeTotal_sound x.checked emptyClosing safe
  obtain ⟨y,ty,path,proj,_⟩ := readback h
  rw [emptySubst,Term.subst_var] at ty path
  rw [project,emptySubst,Term.subst_var,h.erased] at proj
  exact ⟨y,ty.symm,path,proj,proj ▸ h.stopped⟩

/-- Passing the witness to a live frame passes exactly the saved
runtime argument after erasure. -/
theorem Stops.resume (h : Stops s x y) (f : Frame ds y.type) :
    erase (y.plug f).term =
      .app f.grade (erase f.fn) (observeTotal s x.checked emptyClosing).1 := by
  rw [h.actual]
  change erase (.app f.grade f.fn y.term) = _
  rw [erase,ite_eq_right f.live]

/-- Each event applies its checked frame to the actual weak representative.
The tail must start there, including every live field and callback. -/
inductive Executes (p : Protocol ds E V) (s : Strategy) :
    Cursor ds → List E → List V → Cursor ds → Prop where
  | nil {x : Cursor ds} : Executes p s x [] [] x
  | cons {x y z : Cursor ds} {es : List E} {vs : List V} {e : E} {t : Cursor ds} :
      x.advance p e = some t → Stops s t y →
      Executes p s y es vs z → Executes p s x (e :: es) (y.label p :: vs) z

theorem Executes.reference (run : Executes p s x es vs y) :
    x.play p es = some (vs,y.normal) := by
  induction run with
  | nil => rfl
  | @cons x y _ es _ e t offer stopped _ ih =>
    have step : x.next p e = some y.normal := by rw [Cursor.next,offer,Option.map_some,stopped.normal]
    rw [Cursor.play,step]
    simp only [bind,Option.bind_some,Cursor.play_normal,ih,Cursor.label,Cursor.normal_idem]
    rfl

/-- Every finite legal script runs on either selective strategy.
The source endpoint is the normal form of the saved representative. -/
theorem execute_iff (safe : s ≠ .eagerArms) :
    x.play p es = some (vs,z) ↔ ∃ y, Executes p s x es vs y ∧ y.normal = z := by
  refine ⟨?_,by rintro ⟨y,run,rfl⟩; exact run.reference⟩
  induction es generalizing x vs with
  | nil =>
    intro eq
    cases eq
    exact ⟨_,.nil,rfl⟩
  | cons e es ih =>
    rw [Cursor.play,Cursor.next]
    cases offer : x.advance p e with
    | none => intro h; contradiction
    | some t =>
      obtain ⟨y,stopped⟩ := stop safe t
      simp only [Option.map_some,stopped.normal,bind,Option.bind_some,Cursor.play_normal,
        Cursor.label,Cursor.normal_idem]
      cases tail : y.play p es with
      | none => intro h; contradiction
      | some pair =>
        obtain ⟨ws,z'⟩ := pair
        intro eq
        cases eq
        obtain ⟨u,run,last⟩ := ih tail
        exact ⟨u,.cons offer stopped run,last⟩

theorem Executes.append (first : Executes p s x es vs y) (second : Executes p s y fs ws z) :
    Executes p s x (es ++ fs) (vs ++ ws) z := by
  induction first with
  | nil => exact second
  | cons offer stopped _ ih => exact .cons offer stopped (ih second)

/-- Split a run without changing its actual final residual. -/
theorem Executes.split (run : Executes p s x (es ++ fs) vs z) :
    ∃ y a b, vs = a ++ b ∧ Executes p s x es a y ∧ Executes p s y fs b z := by
  induction es generalizing x vs with
  | nil => exact ⟨x,[],vs,rfl,.nil,run⟩
  | cons e es ih =>
    rw [List.cons_append] at run
    cases run with
    | cons offer stopped tail =>
      obtain ⟨u,a,b,rfl,first,last⟩ := ih tail
      exact ⟨u,_::a,b,rfl,.cons offer stopped first,last⟩

/-- Any saved representative from a completed prefix suffices. Even
changing strategy at the pause preserves the observations and the
normal form of the endpoint. -/
theorem Executes.resume {r : Strategy} (first : Executes p s x es vs y)
    (safe : r ≠ .eagerArms) :
    x.play p (es ++ fs) = some (vs ++ ws,z) ↔
      ∃ u, Executes p r y fs ws u ∧ u.normal = z := by
  rw [← execute_iff safe,Cursor.play_append,first.reference]
  simp only [bind,Option.bind_some,Cursor.play_normal]
  cases y.play p fs with
  | none => exact iff_of_false (by intro h; contradiction) (by intro h; contradiction)
  | some pair => cases pair; simp [pure]

theorem Bisimulation.execute {q : Protocol ds E V} {R : Cursor ds → Cursor ds → Prop}
    (h : Bisimulation p q R) (rel : R x.normal y.normal)
    (run : Executes p s x es vs z) {r : Strategy} (safe : r ≠ .eagerArms) :
    ∃ w, Executes q r y es vs w ∧ R z.normal w.normal := by
  rcases h.agree rel es with ⟨l,_⟩ | ⟨_,_,_,l,k,last⟩
  · rw [run.reference] at l; contradiction
  · rw [run.reference] at l
    cases l
    obtain ⟨w,tail,rfl⟩ := (execute_iff safe).mp k
    exact ⟨w,tail,last⟩

end Linea.Core.Mixed.Runtime.Script
