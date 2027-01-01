import Linea.Core.Spine

/-! Recover the actual arguments of a successful contraction in order.
The eliminator and constructor may use different parameter expressions. -/
namespace Linea.Core.Dispatch
variable {d n k : Nat} {b : Bool}

def uniform (q : Grade) (ts : List (Term k)) : Args k := ts.map (fun t => (q,t))
def many (q : Grade) (f : Term k) (ts : List (Term k)) := applyArgs f (uniform q ts)

def block (D : Family d) (ps : List (Term (d+n))) (P : Term (d+n)) (ms : List (Term (d+n))) :=
  many D.methodGrade (.app .zero (many .zero D.elim.term ps) P) ms

def indexed (f : Term (d+n)) : Index d b n → Term (d+n)
  | .none => f
  | .atTerm i => .app .zero f i

def suffix : Index d b n → Args (d+n)
  | .none => []
  | .atTerm i => [(.zero,i)]

def env (k : Nat) (ps : List (Term (d+n))) : Subst (d+k) (d+n) :=
  parameters k (uniform .zero ps)

theorem env_fixed (ps : List (Term (d+n))) : Fixed (env k ps) :=
  by unfold env parameters; exact Subst.preserves_ofLocals _ _

private theorem splitArgs {q : Grade} {gs : List Grade} {xs : Args k} {r}
    (h : xs.map Prod.fst = List.replicate r q ++ gs) :
    ∃ ts ys, ts.length = r ∧ xs = uniform q ts ++ ys ∧ ys.map Prod.fst = gs := by
  induction r generalizing xs with
  | zero => exact ⟨[],xs,rfl,rfl,h⟩
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append] at h
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨_,x⟩ := p
      obtain ⟨rfl,h⟩ := List.cons.inj h
      obtain ⟨ts,ys,l,rfl,e⟩ := ih h
      exact ⟨x::ts,ys,by simp [l],rfl,e⟩

private theorem splitIndex (o : Option (Term k)) (xs : Args (d+n))
    (h : xs.map Prod.fst = if o.isSome then [.zero] else []) :
    ∃ i : Index d o.isSome n, xs = suffix i := by
  cases o with
  | none => exact ⟨.none,by simpa [suffix] using h⟩
  | some a =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨q,x⟩ := p
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨.atTerm x,rfl⟩

private theorem selection {α} (cs : List α) (p : α → Bool) {c}
    (h : cs.find? p = some c) : cs.findIdx p < cs.length := by
  exact List.findIdx_lt_length_of_exists ⟨c,List.mem_of_find?_eq_some h,List.find?_some h⟩

private theorem lastPrefix (D : Family d) (ps : List (Term (d+n))) (P : Term (d+n))
    (ms : List (Term (d+n))) (i : Index d D.index.isSome n) :
    applyArgs (head D.elim.level)
      (uniform .zero (ps ++ [P]) ++ (uniform D.methodGrade ms ++ suffix i)) =
      indexed (block D ps P ms) i := by
  rw [append,append]
  unfold uniform
  rw [List.map_append,append]
  generalize D.index.isSome = b at i
  cases i <;> rfl

variable {ds : Families d} {x y : Term (d+n)}

/-- The recursive operator keeps the eliminator parameters. Substitution
in field indices uses the constructor parameters instead. -/
theorem decompose (h : step ds x = some y) :
    ∃ (r : Rule d) (c : r.scheme.Ctor) (ps qs : List (Term (d+n))) (P : Term (d+n))
      (ms : List (Term (d+n))) (i : Index d r.scheme.index.isSome n) (fs : Args (d+n)) (f : Term (d+n)),
      find ds r.key.level = some r ∧ pick r.owner c.key.level = some c ∧
      ps.length = r.scheme.arity ∧ qs.length = r.scheme.arity ∧ ms.length = r.scheme.ctors.length ∧
      fs.map Prod.fst = fieldGrades c.fields ∧
      ms[r.scheme.ctors.findIdx (fun a => a.key.level.val == c.key.level.val)]? = some f ∧
      x = .app r.scheme.scrut (indexed (block r.scheme ps P ms) i)
        (applyArgs (many .zero c.key.term qs) fs) ∧
      y = supply r.scheme (block r.scheme ps P ms) f (env r.scheme.arity qs) c.fields fs := by
  obtain ⟨r,c,xs,ys,match',rfl,rfl⟩ := parts h
  let D := r.owner
  obtain ⟨he,hc,hx,hy⟩ := match'
  rw [elimGrades,List.append_assoc] at hx
  obtain ⟨ts,zs,lt,rfl,hz⟩ := splitArgs hx
  obtain ⟨ms,ws,lm,rfl,hw⟩ := splitArgs hz
  obtain ⟨qs,fs,lq,rfl,hf⟩ := splitArgs hy
  obtain ⟨i,rfl⟩ := splitIndex D.index ws hw
  obtain ⟨ps,P,rfl⟩ : ∃ ps P, ts = ps ++ [P] := by
    cases e : ts.reverse with
    | nil => rw [List.reverse_eq_nil_iff.mp e,List.length_nil] at lt; contradiction
    | cons P ps => exact ⟨ps.reverse,P,by rw [← List.reverse_reverse ts,e,List.reverse_cons]⟩
  rw [List.length_append,List.length_singleton] at lt
  replace lt := Nat.succ.inj lt
  change ps.length = D.arity at lt
  change qs.length = D.arity at lq
  change ms.length = D.ctors.length at lm
  let j := D.ctors.findIdx (fun a => a.key.level.val == c.key.level.val)
  have bound : j < ms.length := by rw [lm]; exact selection _ _ hc
  refine ⟨r,c,ps,qs,P,ms,i,fs,ms[j],he,hc,lt,lq,lm,hf,List.getElem?_eq_getElem bound,?_,?_⟩
  · rw [call]
    rw (config := {transparency := .default}) [lastPrefix r.scheme ps P ms i,append]
    rfl
  · have params : parameters (d := d) D.arity (uniform .zero qs ++ fs) = env D.arity qs := by
      funext z
      cases z using Slot.cases (d := d) (n := D.arity) with
      | g j => simp only [env,parameters,Subst.ofLocals,Slot.split_decl]
      | l j =>
        simp only [env,parameters,Subst.ofLocals_loc,arg]
        rw [List.getElem?_append_left (by simp [uniform,lq]; omega)]
    have take : (uniform .zero (ps ++ [P]) ++ (uniform D.methodGrade ms ++ suffix i)).take
        (D.arity+1+D.ctors.length) = uniform .zero (ps ++ [P]) ++ uniform D.methodGrade ms := by
      rw [← List.append_assoc]
      have e : (uniform .zero (ps ++ [P]) ++ uniform D.methodGrade ms).length =
          D.arity+1+D.ctors.length := by simp [uniform,lt,lm]; omega
      rw [← e,List.take_left]
    have chosen : arg (uniform .zero (ps ++ [P]) ++ (uniform D.methodGrade ms ++ suffix i))
        (D.arity+1+j) = ms[j] := by
      rw [arg,List.getElem?_append_right (by simp [uniform,lt])]
      simp only [uniform,List.length_map,List.length_append,List.length_singleton,lt,
        Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by simpa),List.getElem?_map,List.getElem?_eq_getElem bound]
      rfl
    have drop : (uniform .zero qs ++ fs).drop D.arity = fs := by
      have e : (uniform .zero qs).length = D.arity := by simp [uniform,lq]
      rw [← e,List.drop_left]
    dsimp only [contract]
    rw [take,params,chosen,drop,append]
    simp only [uniform,List.map_append,append]
    rfl

end Linea.Core.Dispatch
