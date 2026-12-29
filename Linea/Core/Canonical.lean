import Linea.Core.Shape

namespace Linea.Core
open Dispatch
variable {d n : Nat} {ds : Library d} {D : Family d} {j : Fin d} {xs : Args (d+n)}
  {x y f A : Term (d+n)} {B : Term (d+(n+1))} {q : Grade} {i : Nat}

theorem Steps.univ (p : Steps ds (.univ i) x) : x = .univ i := by
  induction p with
  | nil => rfl
  | snoc _ e ih => subst ih; cases e with | root h => contradiction

theorem Conv.univ_inj {k} (ok : ds.load = true) (e : Conv ds (.univ (n := d+n) i) (.univ k)) :
    i = k := by
  obtain ⟨_,l,r⟩ := e.join ok
  exact Term.univ.inj (l.univ.symm.trans r.univ)

theorem Conv.univ_pi (ok : ds.load = true) (e : Conv ds (.univ i) (.pi q A B)) : False := by
  obtain ⟨_,l,r⟩ := e.join ok
  obtain ⟨_,_,rfl,_⟩ := pathPi r
  cases l.univ

theorem Conv.rigid_pi (ok : ds.load = true) (hj : find ds j = none)
    (e : Conv ds (applyArgs (head j) xs) (.pi q A B)) : False := by
  obtain ⟨_,l,r⟩ := e.join ok
  obtain ⟨_,_,rfl,_⟩ := pathPi r
  obtain ⟨_,eq,_⟩ := steps_spine hj l
  have h := congrArg (fun t => view (d := d) t []) eq
  rw [view_args] at h
  contradiction

theorem Conv.rigid_univ (ok : ds.load = true) (hj : find ds j = none)
    (e : Conv ds (applyArgs (head j) xs) (.univ i)) : False := by
  obtain ⟨_,l,r⟩ := e.join ok
  rw [r.univ] at l
  obtain ⟨_,eq,_⟩ := steps_spine hj l
  have h := congrArg (fun t => view (d := d) t []) eq
  rw [view_args] at h
  contradiction

namespace Canonical
/-- Keep the consumed and remaining grades in one equation, including
the erased prefix. A family head can only end in a universe. -/
inductive Track (ds : Library d) : {n : Nat} → Term (d+n) → End d → List Grade → Prop where
  | sort : Track ds t .sort qs
  | data {D : Family d} {c : D.Ctor} {n} {xs : Args (d+n)} {qs} :
      D ∈ ds → c ∈ D.ctors → xs.map Prod.fst ++ qs = ctorGrades D c →
      Track ds (applyArgs (head c.key.level) xs) (.data D) qs
  | elim {r : Rule d} {n} {xs : Args (d+n)} {qs} :
      find ds r.key.level = some r → xs.map Prod.fst ++ qs = elimGrades r.scheme →
      Track ds (applyArgs (head r.key.level) xs) (.scrut r.scheme) qs

theorem Track.next {z qs} (h : Track ds f z (q :: qs)) (x : Term (d+n)) :
    Track ds (.app q f x) z qs := by
  cases h with
  | sort => exact .sort
  | @data D c _ us _ hd hc eq =>
    have a := Track.data (xs := us ++ [(q,x)]) (qs := qs) hd hc (by simpa using eq)
    rw [Dispatch.append] at a
    exact a
  | @elim D _ us _ hd eq =>
    have a := Track.elim (xs := us ++ [(q,x)]) (qs := qs) hd (by simpa using eq)
    rw [Dispatch.append] at a
    exact a

inductive Class (ds : Library d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
  | lam {n : Nat} {q : Grade} {a U : Term (d+n)} {b t : Term (d+(n+1))} :
      Conv ds (.pi q a b) U → Class ds (.lam q a t) U
  | spine {n : Nat} {t U a : Term (d+n)} :
      Track ds t z qs → Shape z qs U → Conv ds U a → Class ds t a

theorem Class.conv (h : Class ds x A) (e : Conv ds A y) : Class ds x y := by
  cases h with
  | lam g => exact .lam (g.trans e)
  | spine tr form g => exact .spine tr form (g.trans e)

theorem Class.value (ok : ds.load = true) (hd : D ∈ ds)
    (h : Class ds x (applyArgs (head D.key.level) xs)) : Value D x := by
  have r := disjoint ok hd (.head _)
  cases h with
  | lam e => exact (e.symm.rigid_pi ok r).elim
  | spine tr ty e =>
    cases ty with
    | sort => exact (e.symm.rigid_univ ok r).elim
    | more | scrut => exact (e.symm.rigid_pi ok r).elim
    | data =>
      cases tr with
      | @data E c _ ys _ he hc eq =>
        have a := (e.apps_inj ok (disjoint ok he (.head _)) r).1
        have u := owner ok he hd (i := D.key.level.val) (by simp [layout,a]) (by simp [layout])
        cases u
        exact ⟨c,hc,ys,rfl,by simpa using eq⟩

theorem Class.apply (ok : ds.load = true) (hf : Class ds f (.pi q A B)) (hx : Class ds x A)
    (nf : Normal ds (.app q f x)) : Class ds (.app q f x) (B.instantiate x) := by
  cases hf with
  | lam e =>
    cases (e.pi_inj ok).1
    exact (nf .beta).elim
  | spine tr ty e =>
    cases ty with
    | sort => exact (e.univ_pi ok).elim
    | data =>
      cases tr with
      | data hd _ _ => exact (e.rigid_pi ok (disjoint ok hd (.head _))).elim
    | more form =>
      obtain ⟨rfl,_,cod⟩ := e.pi_inj ok
      exact .spine (tr.next x) (form.sub (Subst.preserves_instantiate x)) (cod.instantiate (.refl _))
    | @scrut _ D _ _ =>
      obtain ⟨rfl,dom,_⟩ := e.pi_inj ok
      cases tr with
      | @elim r _ us _ hd eq =>
        have mem := (selected hd).1
        obtain ⟨c,hc,ys,rfl,hy⟩ := Class.value ok mem (hx.conv dom.symm)
        have m : Match ds r c us ys := ⟨hd,picked ok mem hc,by simpa [elimGrades,Rule.scheme,Family.methodGrade,Family.recursive] using eq,hy⟩
        exact (nf (.root m.step)).elim

theorem globalSlot (ok : ds.load = true) (i : Fin d) :
    Class ds (n := 0) (.var i) (ds.types i) := by
  obtain ⟨k,T,mem,rfl⟩ := Library.covers ok i
  have ht : ds.types (Slot.decl (n := 0) k.level) = T := Library.entry ok mem
  rw [ht]
  obtain ⟨D,hd,he⟩ := List.mem_flatMap.mp mem
  rw [Family.entries,List.mem_append,List.mem_cons] at he
  rcases he with (e|e)|e
  · cases e
    unfold Family.familyType
    cases D.index with
    | none => exact .spine .sort (Shape.bind _ .sort) (.refl _)
    | some a => exact .spine .sort (Shape.bind _ (.more .sort)) (.refl _)
  · obtain ⟨c,hc,e⟩ := List.mem_map.mp e
    cases e
    exact .spine (.data (xs := []) hd hc rfl)
      (Shape.bind _ (constructor c.fields (base D))) (.refl _)
  · obtain ⟨r,hr,eq⟩ := List.mem_map.mp e
    cases eq
    exact .spine (.elim (xs := []) (found ok hd hr) rfl) (eliminator r.scheme) (.refl _)

theorem classify {Γ : Context (d+n)} (ok : ds.load = true) (h : Typed ds Γ x A)
    (empty : n = 0) (ctx : HEq Γ ds.types) (nf : Normal ds x) : Class ds x A := by
  induction h with
  | var => subst empty; cases ctx; exact globalSlot ok _
  | univ | pi => exact .spine .sort .sort (.refl _)
  | lam => exact .lam (.refl _)
  | conv _ _ e ih _ => exact (ih empty ctx nf).conv e
  | app _ _ _ _ _ _ ih jh =>
    exact Class.apply ok (ih empty ctx (fun _ r => nf (.appL r))) (jh empty ctx (fun _ r => nf (.appR r))) nf

end Canonical

/-- A closed normal term at a declared family is a fully applied
constructor at exactly its grades. Normality is an input. -/
theorem canonical {t : Term d} {us : Args d} (ok : ds.load = true) (hd : D ∈ ds)
    (typed : Typed ds (n := 0) ds.types t (applyArgs (head D.key.level) us))
    (nf : Normal ds (n := 0) t) : Value D (n := 0) t :=
  Canonical.Class.value ok hd (Canonical.classify ok typed rfl HEq.rfl nf)

end Linea.Core
