import Linea.Console.Protocol

namespace Linea.Console
open Core Core.Checker Core.Dispatch
variable {d : Nat} {ds : Library d}

variable {x y k s u : Term d} {p : Protocol ds}

private theorem instArrow (a b : Term (d+1)) (x : Term d) :
    (arrow a b).instantiate x = arrow (a.instantiate x) (b.instantiate x) := by
  simp only [arrow,Term.instantiate,Term.subst,Term.subst_weaken]

private theorem instResult (i : Fin d) (x : Term d) :
    (resultBody i).instantiate x = applied i x := rfl

private theorem instRead (i : Fin d) (a x : Term d) :
    (readBody i a).instantiate x = arrow (arrow a x) (applied i x) := by
  rw [readBody,instArrow,instArrow,Term.instantiate_weaken,instResult]
  rfl

private theorem specialize {i : Fin d} {b : Term (d+1)}
    (ok : ds.admit = true) (t : tag ds i (.pi .zero (.univ 0) b) = true)
    (h : Mixed.Has ds (n := 0) ds.types (applied i u)) :
    Ty ds (applied i u) (b.instantiate u) := by
  have f := (tagOk ok t).checks.typed
  have g : Mixed.Principal ds (n := 0) ds.types (slot i) (.pi .zero (.univ 0) b) :=
    ⟨f,fun h' => Mixed.Typed.unique (ready ok) f h'⟩
  exact (g.advance (ready ok) h).2.ty

private theorem parameter (p : Protocol ds)
    (e : Mixed.Conv ds.program (n := 0) (applied p.family u) (applied p.family s)) :
    Mixed.Conv ds.program (n := 0) u s := by
  obtain ⟨_,m,h,_⟩ := matchesTable_iff.mp p.shape
  have loaded := Library.loaded p.admitted
  have r := Mixed.family_rigid loaded m
  rw [h] at r
  have rel := (Mixed.Conv.apps_inj (d := d) (n := 0) (xs := [(.zero,u)]) (ys := [(.zero,s)])
    (Mixed.disjoint loaded) r r e).2
  cases rel with | cons h => exact h

/-- The reply must be consumed by the *actual* callback, at the original state type. -/
def Resumes (p : Protocol ds) (s : Term d) : Stop d → Prop
  | .done _ => True
  | .read f => ∀ {x}, Ok ds x p.answer.ty → Ok ds (call f x) s
  | .write _ f => ∀ {x}, Ok ds x p.ack.ty → Ok ds (call f x) s

private theorem resume {a : Term d} (p : Protocol ds) (hs : Ty ds s (.univ 0))
    (hk : Ty ds k (arrow a u)) (paid : Usage.Demand (n := 0) ds.signature k Budget.empty)
    (eq : Mixed.Conv ds.program (n := 0) (applied p.family u) (applied p.family s))
    (hx : Ok ds x a) : Ok ds (call k x) s := by
  have v := applyOk (ds := ds) ⟨p.admitted,trivial,hk,paid⟩ hx
  exact ⟨p.admitted,trivial,.conv v.checks.typed hs (parameter p eq),v.checks.usage⟩

/-- Constructor inversion also recovers the allowance for the last field.
No extra recognition or rechecking premise is needed. -/
theorem coverage (p : Protocol ds) (hs : Ty ds s (.univ 0))
    (h : Ok ds x (applied p.family s)) (nf : NF ds x) :
    ∃ r u, x = encoded p u r ∧ Resumes p s r := by
  have ok := p.admitted
  obtain ⟨j,xs,m,rfl⟩ := inspect (us := [(.zero,s)]) ok p.shape h.checks.typed nf
  simp only [stepRows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨e,g⟩ | ⟨e,g⟩ | ⟨e,g⟩ <;> subst j
  · rcases xs with _ | ⟨⟨q,u⟩,_|⟨⟨r,o⟩,_|_⟩⟩ <;> simp at g
    obtain ⟨rfl,rfl⟩ := g
    change Ok ds (call (applied p.stop u) o) _ at h
    have ht := specialize (u := u) ok p.doneTy (Mixed.Has.fn ⟨_,h.checks.typed⟩)
    rw [doneBody,instArrow,Term.instantiate_weaken,instResult] at ht
    have ho := (peel ok ht h.checks.typed).1
    obtain ⟨v,rfl⟩ := p.outcome.covers ho (fun _ z => nf (.appR z))
    exact ⟨.done v,u,rfl,trivial⟩
  · rcases xs with _ | ⟨⟨q,u⟩,_|⟨⟨r,f⟩,_|_⟩⟩ <;> simp at g
    obtain ⟨rfl,rfl⟩ := g
    change Ok ds (call (applied p.read u) f) _ at h
    have ht := specialize (u := u) ok p.readTy (Mixed.Has.fn ⟨_,h.checks.typed⟩)
    rw [instRead] at ht
    obtain ⟨hf,eq⟩ := peel ok ht h.checks.typed
    have run := (tagOk ok p.readTy).checks.usage.running.app .zero u
    exact ⟨.read f,u,rfl,fun {_} harg => resume p hs hf (lastPaid run h) eq harg⟩
  · rcases xs with _ | ⟨⟨q,u⟩,_|⟨⟨r,b⟩,_|⟨⟨z,f⟩,_|_⟩⟩⟩ <;> simp at g
    obtain ⟨rfl,rfl,rfl⟩ := g
    change Ok ds (call (call (applied p.write u) b) f) _ at h
    have ht := specialize (u := u) ok p.writeTy (Mixed.Has.fn (Mixed.Has.fn ⟨_,h.checks.typed⟩))
    rw [writeBody,instArrow,Term.instantiate_weaken,instRead] at ht
    obtain ⟨hb,hf,eq⟩ := twoFields ok ht h.checks.typed
    obtain ⟨v,rfl⟩ := p.byte.covers hb (fun _ t => nf (.appL (.appR t)))
    have run := ((tagOk ok p.writeTy).checks.usage.running.app .zero u).app .one (p.byte.put v)
    exact ⟨.write v f,u,rfl,fun {_} harg => resume p hs hf (lastPaid run h) eq harg⟩

end Linea.Console
