import Linea.Core.Mixed.SemanticRowFields
import Linea.Core.Mixed.RealData
import Linea.Core.Semantics.Soundness

/-! Recover the actual arguments of a saturated data family. The
carrier parameter is located by its ordinal. No graph realization
of the receiver is needed to identify the type of that parameter. -/
namespace Linea.Core.Mixed.Real
open Semantics Domain Operations GraphBase GraphBuild
open Dispatch (parameters many uniform applyArgs)
variable {d n k : Nat}

structure LayerSite (ds : Table d) (B : Receiver d) (l : Layer d k) (e : Val (d+k))
    (v : Val (d+B.arity)) (w : Val d) (Γ : Context (d+k)) (R : Term (d+k)) : Prop where
  ok : admit ds = true
  codes : DataCodes ds w
  prior : Prior (types ds) w B.key.level
  env : ∀ j, e (Slot.decl j) = w (Slot.decl (n := 0) j)
  globals : ∀ j, Γ (Slot.decl j) =
    (types ds (Slot.decl (n := 0) j)).subst (fun i => .var (Slot.decl i.rev))
  args : ∀ a ∈ l.args, ∀ A, Literal.Derives d Γ a A → H (den a e) (den A e)
  head : ∀ A, Literal.Derives d Γ R A → den A e =
    match B.index with
    | none => atom (.u B.level)
    | some J => node .pi (den J v) (lam fun _ => atom (.u B.level))
  formed : ∃ A, Literal.Derives d Γ
    (resultType (catalog ds) none R Term.var (.layer (indexed := B.index.isSome) l)) A
  validLayer : layerOK (catalog ds) B.key.level B.index.isSome B.level B.intros l = true
  bound : smallResult (catalog ds) Γ B.level (.layer (indexed := B.index.isSome) l) = true
  intro : ∃ i, i ∈ B.intros
  before : ∀ F, resolve (catalog ds) l.target = some F → F.key.level.val < B.key.level.val

namespace Rows

variable {ds : Table d} {B : Receiver d} {l : Layer d k}
  {e : Val (d+k)} {v : Val (d+B.arity)} {w : Val d} {Γ : Context (d+k)}
  {R : Term (d+k)} {F : Family d}

def domain (a : Option (Term (d+n))) (v : Val (d+n)) :=
  den (a.getD (.univ 0)) v

theorem valid_iff {a : Option (Term (d+n))} {v : Val (d+n)} {i : D} :
    Good a.isSome (domain a v) i ↔ valid a v i := by cases a <;> exact Iff.rfl

private theorem literalSpine (ps : Parameters d n) {key : Key d} {a : Term (d+n)}
    {s : Subst (d+n) (d+k)} {A : Term (d+k)} (hs : Fixed s)
    (lookup : Γ (Slot.decl key.level) =
      (ps.bind a).subst (fun i => .var (Slot.decl i.rev)))
    (h : Literal.Derives d Γ (many .zero key.term (ps.values s)) A) :
    A = a.subst s ∧ ∀ i : Fin n, Literal.Derives d Γ (s (Slot.loc i))
      (((ps.context (types ds)) (Slot.loc i)).subst s) := by
  induction ps generalizing A with
  | nil =>
    have eq : (fun i : Fin d => Term.var (n := d+k) (Slot.decl i.rev)) = s := by
      funext i
      cases i using Slot.cases (d := d) (n := 0) with
      | l j => exact Fin.elim0 j
      | g j => rw [Slot.decl_rev, hs j]; rfl
    rw [Parameters.bind,eq] at lookup
    have ty : Γ (Slot.decl key.level) = A := Option.some.inj h.complete
    exact ⟨ty.symm.trans lookup,fun i => Fin.elim0 i⟩
  | @snoc n ps t ih =>
    simp only [Parameters.values,many,uniform,List.map_append,Dispatch.append] at h
    let z : Subst (d+n) (d+k) := fun i => s i.succ
    have hz : Fixed z := by
      intro j
      unfold z
      rw [← Slot.decl_succ]
      exact hs j
    have pushSub (t : Term (d+n)) : t.weaken.subst s = t.subst z := by
      rw [Term.weaken,Term.subst_rename]
    cases h with
    | app hf hx =>
      obtain ⟨eq,sub⟩ := ih (a := .pi .zero t a) hz lookup hf
      rw [Term.subst] at eq
      obtain ⟨_,rfl,rfl⟩ := Term.pi.inj eq
      constructor
      · rw [Term.open_sub]
        have he : Slot.cons (s 0) z = s := by funext i; cases i using Fin.cases <;> rfl
        rw [he]
      · intro i
        cases i using Fin.cases with
        | zero =>
          change Literal.Derives d Γ (s 0) (t.weaken.subst s)
          rwa [pushSub]
        | succ i =>
          change Literal.Derives d Γ (z (Slot.loc i))
            (((ps.context (types ds)) (Slot.loc i)).weaken.subst s)
          rw [pushSub]
          exact sub i

theorem paramsDenote {s : Subst (d+k) (d+n)} (hs : Fixed s)
    (l : Layer d k) (m : Nat) (t : Term (d+n)) (f : Val (d+n)) :
    (fun i => den (parameters m (l.actuals s t) i) f) =
      MapGraph.params m l (fun i => den (s i) f) (den t f) := by
  have values : vals f (l.actuals s t) = MapGraph.actuals l (fun j => den (s j) f) (den t f) := by
    simp only [vals, Layer.actuals, MapGraph.actuals, List.map_append, List.map_take, List.map_drop,
      List.map_cons, List.map_nil, List.map_map, Function.comp_def, Operations.subst]
  funext i
  cases i using Slot.cases (d := d) (n := m) with
  | l i =>
    rw [parameters, Subst.ofLocals, Slot.split_loc, MapGraph.params, Slot.split_loc,
      ← values, Dispatch.arg, vals, List.getElem?_map]
    cases (l.actuals s t)[m-1-i.val]? <;> rfl
  | g j =>
    rw [parameters, Subst.ofLocals, Slot.split_decl, MapGraph.params, Slot.split_decl, hs]

theorem replace {m : Nat} (len : l.args.length + 1 = m) (bound : l.carrier < m)
    (e : Val (d+k)) (A S : D) {Y : D → D} {J : D} {b : Bool}
    (read : ∀ i, Good b J i → atArg b S i = Y i) :
    Replace (m - 1 - l.carrier) (fixedSlot l.carrier m)
      (MapGraph.params m l e A) (MapGraph.params m l e S) b J Y := by
  let s : Subst (d+k) (d+(k+2)) := fun j => .var j.succ.succ
  have hs : Fixed s := by intro j; rw [Slot.decl_succ,Slot.decl_succ]; rfl
  let f := push (push e A) S
  have eq (t : Term (d+(k+2))) : (fun i => den (parameters m (l.actuals s t) i) f) =
      MapGraph.params m l e (den t f) := paramsDenote hs l m t f
  obtain ⟨agree,slot⟩ := Layer.actual_pair len bound s (.var 1) (.var 0)
  change Replace _ _ (MapGraph.params _ _ _ (den (.var 1) f))
    (MapGraph.params _ _ _ (den (.var 0) f)) _ _ _
  rw [← eq,← eq]
  exact ⟨fun i hi => congrArg (fun t => den t f) (agree i hi),by
    intro i hi j hj
    rw [(slot i hi).2]
    exact read j hj⟩

private theorem ordinaryParam (len : l.args.length + 1 = n) (bound : l.carrier < n)
    (R : Term (d+k)) (i : Fin n) (ok : fixedSlot l.carrier n (Slot.loc (d := d) i) = true) :
    parameters n (l.actuals Term.var R) (Slot.loc i) ∈ l.args := by
  let xs := l.args.map fun a => (Grade.zero,a)
  have hl : xs.length = l.args.length := List.length_map _
  have lt : (xs.take l.carrier).length = l.carrier := by
    rw [List.length_take,hl,Nat.min_eq_left (by omega)]
  have ne : i.val + l.carrier + 1 ≠ n := by
    intro hi
    change (!(i.val + l.carrier + 1 == n)) = true at ok
    rw [hi,show (n == n) = true from Nat.beq_refl n] at ok
    contradiction
  simp only [parameters,Subst.ofLocals_loc,Dispatch.arg,Layer.actuals,Term.subst_var,
    List.append_assoc,List.singleton_append]
  change (((xs.take l.carrier ++ (Grade.zero,R) :: xs.drop l.carrier)[n-1-i.val]?).map _).getD _ ∈ _
  have mem {a} (ha : a ∈ xs) : a.2 ∈ l.args := by
    obtain ⟨_,hx,rfl⟩ := List.mem_map.mp ha
    exact hx
  rcases Nat.lt_or_ge (n-1-i.val) l.carrier with h | h
  · rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    exact mem (List.mem_of_mem_take (List.getElem_mem _))
  · rw [List.getElem?_append_right (by omega),lt]
    generalize hm : n-1-i.val-l.carrier = m
    cases m with
    | zero => exfalso; omega
    | succ m =>
      rw [List.getElem?_cons_succ,List.getElem?_eq_getElem (by rw [List.length_drop]; omega)]
      exact mem (List.mem_of_mem_drop (List.getElem_mem _))

private theorem globalsAt (ps : Parameters d n) {f : Val (d+n)}
    (env : ∀ i, f (Slot.decl i) = w (Slot.decl (n := 0) i)) (j : Fin d) :
    den ((ps.context (types ds)) (Slot.decl j)) f = den (types ds (Slot.decl (n := 0) j)) w := by
  induction ps with
  | nil =>
    have eq : f = w := by
      funext i
      cases i using Slot.cases (d := d) (n := 0) with
      | l j => exact Fin.elim0 j
      | g j => exact env j
    rw [eq]; rfl
  | snoc ps a ih =>
    rw [Parameters.context,Slot.decl_succ,Context.push,Slot.cons_succ,Term.weaken,Operations.rename]
    exact ih fun i => by rw [← Slot.decl_succ]; exact env i

/-- Saturated literal applications reveal the types of all parameters.
Only ordinary arguments require realizers. The carrier contributes
its declared sort even if the receiver slot is still being assembled. -/
theorem scopeAt (site : LayerSite ds B l e v w Γ R)
    (target : resolve (catalog ds) l.target = some F)
    (len : l.args.length + 1 = F.arity) (bound : l.carrier < F.arity) :
    Scoped (F.arity - 1 - l.carrier) (fixedSlot l.carrier F.arity)
      (allowed (fun j => j.val < F.key.level.val)) (F.params.context (types ds))
      (MapGraph.params F.arity l e (den R e)) B.index.isSome (domain B.index v) := by
  obtain ⟨A,form⟩ := site.formed
  rw [resultType] at form
  simp only [target] at form
  obtain ⟨T,ty⟩ : ∃ T, Literal.Derives d Γ
      (applyArgs F.key.term (l.actuals Term.var R)) T := by
    unfold Layer.apply at form
    split at form
    · exact ⟨_,form⟩
    · cases form with
      | app hf _ => exact ⟨_,hf⟩
  have lookup := site.globals F.key.level
  have key : types ds (Slot.decl (n := 0) F.key.level) = F.familyType :=
    entry (ordered (loaded site.ok)) (Layer.resolved_entries target _ (List.mem_append_left _ List.mem_cons_self))
  rw [key, Family.familyType] at lookup
  let s := parameters F.arity (l.actuals Term.var R)
  have hs : Fixed s := Subst.preserves_ofLocals _ _
  have ty' : Literal.Derives d Γ (many .zero F.key.term (F.params.values s)) T := by
    rw [many,Layer.actual_values _ len]
    exact ty
  have actual := (literalSpine (ds := ds) F.params (key := F.key) hs lookup ty').2
  have eval : (fun j => den (s j) e) = MapGraph.params F.arity l e (den R e) :=
    paramsDenote Subst.preserves_id l _ R e
  have env (i) : MapGraph.params F.arity l e (den R e) (Slot.decl i) =
      w (Slot.decl (n := 0) i) := by
    rw [MapGraph.params,Slot.split_decl,site.env]
  constructor
  · intro i hi
    cases i using Slot.cases (d := d) (n := F.arity) with
    | l j =>
      rw [← eval, ← Operations.subst]
      exact site.args _ (ordinaryParam len bound R j hi.2) _ (actual j)
    | g j =>
      rw [env,globalsAt F.params env]
      have lt := hi.1
      rw [allowed,Slot.split_decl] at lt
      apply site.prior
      rw [Slot.decl_rev]
      exact Nat.lt_trans lt (site.before _ target)
  · intro i hi
    cases i using Slot.cases (d := d) (n := F.arity) with
    | g j => simp only [Slot.decl] at hi; exfalso; omega
    | l j =>
      have hR : s (Slot.loc j) = R := (Layer.actual_pair len bound Term.var R R).2 _ hi |>.1
      have h := actual j
      rw [hR] at h
      refine ⟨B.level,?_⟩
      rw [← eval,← Operations.subst,site.head _ h]
      generalize B.index = idx
      cases idx <;> rfl

/-- Evaluate a family on arbitrary arguments. This is separate from
smallness, since a seed can live above the receiver universe. -/
private theorem evaluate {f : Val (d+n)} (ps : Parameters d n)
    (env : ∀ i, f (Slot.decl i) = w (Slot.decl (n := 0) i))
    {h : Val (d+n) → D} (hc : ∀ u : D → Val (d+n), Vary u → Cont (fun x => h (u x))) :
    params ps (GraphBuild.bind ps h w) (here f) = h f := by
  induction ps with
  | nil =>
    have eq : f = w := by
      funext i
      cases i using Slot.cases (d := d) (n := 0) with
      | l j => exact Fin.elim0 j
      | g j => exact env j
    rw [eq]
    rfl
  | @snoc n ps _ ih =>
    let y := fun i : Fin (d+n) => f i.succ
    let x := f 0
    have eq : f = push y x := by funext i; cases i using Fin.cases <;> rfl
    change app (params ps (GraphBuild.bind ps (fun z => lam fun v => h (push z v)) w)
      (here y)) x = _
    have hy (i) : y (Slot.decl i) = w (Slot.decl (n := 0) i) := by
      unfold y
      rw [← Slot.decl_succ]
      exact env _
    rw [ih hy (fun _ hu => .abs fun _ => hc _ (hu.more (.cst _)))]
    exact (beta (hc _ ((Vary.cst y).more .id)) _).trans (congrArg h eq.symm)

private theorem headEq (site : LayerSite ds B l e v w Γ R)
    {id : InstanceId} (resolved : resolve (catalog ds) id = some F)
    (len : l.args.length + 1 = F.arity) (S : D) :
    feed (e (Slot.decl F.key.level)) (MapGraph.actuals l e S) =
      fork F.ctors (MapGraph.params F.arity l e S) := by
  let s : Subst (d+k) (d+(k+1)) := fun j => .var j.succ
  have hs : Fixed s := by intro j; rw [Slot.decl_succ]; rfl
  let f := push e S
  have eq := congrArg (fun t => den t f) (Layer.head_actual F F.key len s (.var 0))
  have val : vals f (l.actuals s (.var 0)) = MapGraph.actuals l e S := by
    simp only [vals, Layer.actuals, MapGraph.actuals, List.map_append, List.map_take, List.map_drop,
      List.map_cons, List.map_nil, List.map_map, Function.comp_def, Operations.subst]
    rfl
  have para : (fun i => den (parameters F.arity (l.actuals s (.var 0)) i) f) =
      MapGraph.params F.arity l e S := paramsDenote hs l _ (.var 0) f
  have actual : den (F.head F.key) (MapGraph.params F.arity l e S) =
      feed (e (Slot.decl F.key.level)) (MapGraph.actuals l e S) := by
    rw [Operations.subst,para,feedArgs,val,Key.term,den,Slot.decl_succ] at eq
    exact eq
  rw [← actual,Family.head,paramsDen,Key.term,den,MapGraph.params,Slot.split_decl,site.env]
  have code : w (Slot.decl (n := 0) F.key.level) = interp F w := by
    obtain ⟨a,m,rfl⟩ := Option.map_eq_some_iff.mp resolved
    exact site.codes _ (List.mem_of_find?_eq_some m)
  rw [code]
  apply evaluate
  · intro i
    rw [Slot.split_decl,site.env]
  · intro u hu
    unfold fork
    split
    · exact .abs fun _ => GraphCode.codeCont _ hu (.cst _)
    · exact GraphCode.codeCont _ hu (.cst _)

def select (l : Layer d k) (e : Val (d+k)) :=
  match l.selector with
  | none => atom .refl
  | some j => den j e

theorem codeEq (site : LayerSite ds B l e v w Γ R) {src : Option Nat}
    (resolved : resolve (catalog ds) (layerId l src) = some F)
    (len : l.args.length + 1 = F.arity) (idx : l.selector.isSome = F.index.isSome) (S : D) :
    layerCode (catalog ds) src l e S =
      GraphCode.code F.ctors (MapGraph.params F.arity l e S) (select l e) := by
  rw [layerCode,resolved]
  dsimp only
  rw [headEq site resolved len, select, fork]
  cases h : l.selector with
  | none =>
    rw [h] at idx
    rw [ite_eq_right (show ¬ F.index.isSome = true by rw [← idx]; exact Bool.false_ne_true)]
  | some j =>
    rw [h] at idx
    rw [ite_eq_left (show F.index.isSome = true from idx.symm)]
    exact beta (GraphCode.codeCont _ (.cst _) .id) _

end Rows
end Linea.Core.Mixed.Real
