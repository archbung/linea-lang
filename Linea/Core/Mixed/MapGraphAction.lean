import Linea.Core.Mixed.MapGraph

/-! Derive graph action from the terms produced by the mapper. No
local graph has to realize a type or even contain a token. -/
namespace Linea.Core.Mixed.MapGraph
open Semantics Domain Operations Dispatch
variable {d n k : Nat} {b c : Bool} {cat : Catalog d}

private theorem weak (t : Term n) (e : Val n) (x : D) :
    den t.weaken (push e x) = den t e :=
  Operations.rename t Fin.succ (push e x)

private theorem lifted (s : Subst k n) (e : Val n) (x : D) :
    (fun i => den (Subst.lift s i) (push e x)) = push (fun i => den (s i) e) x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact weak _ _ _

private theorem direct_eq (i : Index d b k) (s : Subst (d+k) (d+n))
    (e : Val (d+n)) (g x : Term (d+n)) :
    den (.app .one (i.applyTo g s) x) e =
      direct i (fun j => den (s j) e) (den g e) (den x e) := by
  cases i <;> simp only [Index.applyTo, den, Operations.subst, direct]

theorem reply_eq (p : Reply d b k) (s : Subst (d+k) (d+n))
    (e : Val (d+n)) (g x : Term (d+n)) :
    den (replyAction p s g x) e =
      reply p (fun j => den (s j) e) (den g e) (den x e) := by
  induction p generalizing n with
  | direct i => exact direct_eq _ _ _ _ _
  | bind q a rest ih =>
    rw [replyAction, den, reply]
    apply congrArg lam
    funext y
    rw [ih (n := n+1), ← lifted s e y, weak, den, weak]
    rfl

theorem method_eq (row : ResponseRow d c b k) (s : Subst (d+k) (d+n))
    (e : Val (d+n)) (S g f : Term (d+n)) :
    den (rowAction row s S g f) e =
      method row (fun j => den (s j) e) (den g e) (den f e) := by
  induction row generalizing n with
  | result => rfl
  | field q a rest ih =>
    rw [rowAction, den, method]
    apply congrArg lam
    funext y
    rw [ih (n := n+1), ← lifted s e y, weak, den, weak]
    rfl
  | child q p rest ih =>
    rw [rowAction, den, method]
    apply congrArg lam
    funext y
    rw [ih (n := n+1), ← lifted s e y, weak, den, weak, reply_eq (n := n+1)]
    simp only [weak]
    rfl

private theorem resolved {e : Val (d+n)} (p : Pin cat e) {id : InstanceId}
    {F : Family d} (h : resolve cat id = some F) :
    (∀ c ∈ F.ctors, e (Slot.decl c.key.level) = ctor F c) ∧
    (∀ r ∈ F.rules, e (Slot.decl r.key.level) = elim r.owner) := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  exact p a (List.mem_of_find?_eq_some ha)

theorem arms_eq {F T : Family d} {e : Val (d+n)}
    (ct : ∀ c ∈ T.ctors, e (Slot.decl c.key.level) = ctor T c)
    {args : Args (d+n)} (arity : args.length = T.arity)
    {s : Subst (d+F.arity) (d+n)} {j : Nat}
    {S g f u : Term (d+n)} {as' : List F.Ctor} {ts : List T.Ctor}
    (sub : ∀ t ∈ ts, t ∈ T.ctors)
    (gen : methodActions b j F T s args S g as' ts f = some u) :
    let ms := arms b j F T (fun i => den (s i) e) (den g e) as' ts
    ms.length = as'.length ∧ den u e = feed (den f e) ms := by
  induction as' generalizing f ts with
  | nil =>
    cases ts with
    | nil => cases gen; exact ⟨rfl,rfl⟩
    | cons => contradiction
  | cons a as' ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [methodActions] at gen
      obtain ⟨row,marked,tail⟩ := Option.bind_eq_some_iff.mp gen
      obtain ⟨len,eq⟩ := ih (fun z hz => sub z (.tail _ hz)) tail
      have hd := discarded (vals e args)
      rw [show (vals e args).length = T.arity by simp [vals, arity]] at hd
      rw [den, method_eq, feedArgs, Key.term, den, ct t (sub t (.head _)), ctor, hd] at eq
      simp only [arms, marked, Option.map_some, Option.getD_some, List.length_cons, len]
      exact ⟨trivial,eq⟩

private theorem actuals_length (L : Layer d k) (s : Subst (d+k) (d+n)) (S : Term (d+n)) :
    (L.actuals s S).length = L.args.length + 1 := by
  simp only [Layer.actuals, List.length_append, List.length_take, List.length_map,
    List.length_singleton, List.length_drop]
  omega

private theorem params_eq {s : Subst (d+k) (d+n)} (hs : Fixed s)
    (L : Layer d k) (e : Val (d+n)) (S : Term (d+n)) (m : Nat) :
    (fun i => den (parameters m (L.actuals s S) i) e) =
      params m L (fun j => den (s j) e) (den S e) := by
  have values : vals e (L.actuals s S) = actuals L (fun j => den (s j) e) (den S e) := by
    simp only [vals, Layer.actuals, actuals, List.map_append, List.map_take, List.map_drop,
      List.map_cons, List.map_nil, List.map_map, Function.comp_def, Operations.subst]
  funext i
  cases i using Slot.cases (d := d) (n := m) with
  | l i =>
    rw [parameters, Subst.ofLocals, Slot.split_loc, params, Slot.split_loc, ← values,
      arg, vals, List.getElem?_map]
    cases (L.actuals s S)[m-1-i.val]? <;> rfl
  | g j =>
    rw [parameters, Subst.ofLocals, Slot.split_decl, params, Slot.split_decl, hs]

def piCount {m} : Term m → Nat
  | .pi _ _ u => piCount u + 1
  | _ => 0

private theorem parameters_count {ps : Parameters d k} {a : Term (d+k)} {u : Term d}
    {j : Nat} {l : Option Nat} (h : markParameters b j l ps a = some u) :
    piCount u = piCount a + k := by
  induction ps with
  | nil => cases h; rfl
  | snoc ps A ih =>
    rw [markParameters] at h
    split at h
    · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
      rw [ih rest, piCount]
      omega
    · split at h <;> try contradiction
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
      rw [ih rest, piCount]
      omega

private theorem header_count {F : Family d} {u : Term d}
    {j : Nat} {l : Option Nat} (h : header b j F l = some u) :
    piCount u = F.index.isSome.toNat + F.arity := by
  unfold header at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  rw [parameters_count h]
  cases F.index <;> rfl

theorem header_shape {F T : Family d} {j v u : Nat}
    (ok : aligned b j F T v u = true) :
    F.arity = T.arity ∧ F.index.isSome = T.index.isSome := by
  unfold aligned at ok
  split at ok <;> try contradiction
  rename_i ar
  split at ok <;> try contradiction
  rename_i a z ha hz
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  have h := congrArg piCount ok.1.1.1
  rw [header_count ha, header_count hz] at h
  refine ⟨ar.symm, ?_⟩
  cases hF : F.index.isSome <;> cases hT : T.index.isSome <;> try rfl
  all_goals rw [hF, hT] at h; simp [Bool.toNat] at h; omega

private theorem elim_eq {F : Family d} {e : Val (d+n)} {r : Rule d}
    (pin : e (Slot.decl r.key.level) = elim F)
    {src : Args (d+n)} (arity : src.length = F.arity) (motive : Term (d+n))
    {ms : List D} (hm : ms.length = F.ctors.length) :
    feed (den (.app .zero (applyArgs r.key.term src) motive) e) ms =
      selectIndex F.index.isSome (recG F (pack ms)) := by
  let ys := vals e src ++ [den motive e]
  have hy : ys.length = F.arity+1 := by simp [ys, vals, arity]
  have hs := discarded ys
  rw [hy] at hs
  have he := bundled ms (selectCont F.index.isSome (recCont F))
  rw [hm] at he
  rw [den, feedArgs, Key.term, den, pin]
  change feed (feed (feed (elim F) (vals e src)) [den motive e]) ms = _
  rw [← feedAppend (elim F) (vals e src), elim, hs, he]

private theorem selector_eq {F : Family d} {e : Val (d+n)} {f : Term (d+n)}
    {ms : D} (eq : den f e = selectIndex F.index.isSome (recG F ms))
    {o : Option (Term (d+k))} (ok : o.isSome = F.index.isSome)
    (s : Subst (d+k) (d+n)) :
    den (match o with
      | none => f
      | some i => .app .zero f (i.subst s)) e = recG F ms := by
  rw [← ok] at eq
  cases o with
  | none => exact eq
  | some i =>
    change den (.app .zero f (i.subst s)) e = _
    rw [den, eq]
    exact beta (.cst _) _

variable {boundary : Fin d} {u : Nat} {is : List (Intro d)} {I : Intro d}
  {L : Layer d k} {s : Subst (d+k) (d+n)} {e : Val (d+n)} {S R' g x t : Term (d+n)}

theorem layer_eq (hs : Fixed s) (pin : Pin cat e) (hi : I ∈ is)
    (valid : layerOK cat boundary b u is L = true)
    (gen : layerAction b cat I.level L s S R' g x = some t) :
    den t e = layer b cat I.level L (fun j => den (s j) e) (den S e) (den g e) (den x e) := by
  unfold layerAction at gen
  obtain ⟨F,hF,gen⟩ := Option.bind_eq_some_iff.mp gen
  obtain ⟨T,hT,gen⟩ := Option.bind_eq_some_iff.mp gen
  obtain ⟨r,hr,gen⟩ := Option.bind_eq_some_iff.mp gen
  obtain ⟨f,hf,gen⟩ := Option.bind_eq_some_iff.mp gen
  cases gen
  change resolve cat (L.source I.level) = some F at hF
  change resolve cat L.target = some T at hT
  rw [layerOK, hT] at valid
  simp only [Bool.and_eq_true, List.all_eq_true] at valid
  have matchFT := valid.2 I hi
  rw [hF] at matchFT
  change aligned b L.carrier F T I.level u = true at matchFT
  obtain ⟨arity,idx⟩ := header_shape matchFT
  have lenT := Nat.eq_of_beq_eq_true valid.1.1.1.1.2
  have dst := (actuals_length L s R').trans lenT
  have src := (actuals_length L s S).trans (lenT.trans arity.symm)
  have sel := (beq_iff_eq.mp valid.1.1.1.2).trans idx.symm
  have mem : r ∈ F.rules := List.mem_of_find?_eq_some hr
  have er := (resolved pin hF).2 r mem
  rw [F.owns mem] at er
  obtain ⟨len,eq⟩ := arms_eq (resolved pin hT).1 dst (fun _ h => h) hf
  rw [elim_eq er src _ len, params_eq hs] at eq
  rw [den]
  refine (congrArg (fun h => app h (den x e)) (selector_eq eq sel s)).trans ?_
  rw [unroll, layer, hF, hT]

theorem action_eq {res : Result d b k} (hs : Fixed s) (pin : Pin cat e) (hi : I ∈ is)
    (valid : resultOK cat boundary u is res = true)
    (gen : action cat I.level res s S R' g x = some t) :
    den t e = act cat I.level res (fun j => den (s j) e) (den S e) (den g e) (den x e) := by
  induction res generalizing n with
  | fixed => cases gen; rfl
  | direct i => cases gen; exact direct_eq _ _ _ _ _
  | layer L => exact layer_eq hs pin hi valid gen
  | request q a rest ih =>
    rw [action] at gen
    obtain ⟨body,hbody,h⟩ := Option.bind_eq_some_iff.mp gen
    cases h
    rw [den, act]
    apply congrArg lam
    funext y
    rw [ih hs.lift (pin.push y) (Bool.and_eq_true_iff.mp valid).2 hbody, ← lifted s e y,
      weak, weak, den, weak]
    rfl

theorem template_eq {B : Receiver d}
    {m : Method d B.index.isSome (depth B.arity B.index.isSome)}
    {t : Term (d+(depth B.arity B.index.isSome+3))}
    (ok : receiverOK cat B = true) (hm : m ∈ B.methods) (hi : I ∈ B.intros)
    (gen : template cat B m.result I = some t)
    {e : Val (d+depth B.arity B.index.isSome)} (pin : Pin cat e) (S g x : D) :
    den t (push (push (push e S) g) x) = act cat I.level m.result e S g x := by
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 m hm
  unfold template at gen
  refine action_eq ?_ (((pin.push S).push g).push x) hi (Bool.and_eq_true_iff.mp valid).2 gen
  intro j
  rw [Slot.decl_succ, Slot.decl_succ, Slot.decl_succ]
  rfl

end Linea.Core.Mixed.MapGraph
