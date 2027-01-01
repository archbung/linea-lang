import Linea.Core.Symbolic

/-! Admission of a declaration template. Numeric universe labels refer to
level expressions until specialization. Check each generated row in the
full context and every constructor under its original parameters. -/
namespace Linea.Core.Specialize
variable {d n k : Nat} {b : Bool} (f : Nat → Nat)

def table (ds : Families d) : Families d := ds.map (family f)

theorem rows (ds : Families d) :
    (table f ds).entries = ds.entries.map (fun a => (a.1,a.2.levels f)) := by
  simp only [table,Families.entries,List.flatMap_map,List.map_flatMap,entries]

theorem allocated (ds : Families d) : (table f ds).allocated = ds.allocated := by
  simp only [Families.allocated,rows,List.map_map,Function.comp_def]

theorem types {ds : Families d} (h : ds.allocated = true) :
    (table f ds).types = fun i => (ds.types i).levels f := by
  have size := congrArg List.length (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
  simp only [List.length_map,List.length_range] at size
  funext i
  have valid : i.rev.val < ds.entries.length := size.symm ▸ i.rev.isLt
  simp only [Families.types,rows,List.getElem?_map,List.getElem?_eq_getElem valid]
  rfl

theorem beforeParams (p : Parameters d k) (j : Fin d) :
    (params f p).before j = p.before j := by
  induction p <;> simp only [params,Parameters.before,scope, *]

theorem beforeFields (fs : Fields d b k) (j : Fin d) :
    (fields f fs).before j = fs.before j := by
  have ix {k b} (i : Index d b k) : (index f i).before j = i.before j := by
    cases i <;> simp only [Index.before,index,scope]
  induction fs <;> simp only [fields,Fields.before,scope, *]

theorem annotations (D : Family d) : (family f D).annotations = D.annotations := by
  cases D with
  | mk key k p i u cs r l more =>
    cases i <;> simp only [Family.annotations,family,beforeParams,Option.all,List.all_map,
      Function.comp_def,ctor,beforeFields,scope] <;> rfl

theorem singleton (D : Family d) : (family f D).singleton = D.singleton := by
  obtain ⟨_,_,_,i,_,cs,_,_,_⟩ := D
  cases i <;> cases cs with
  | nil => rfl
  | cons c cs =>
    cases cs with
    | cons => obtain ⟨_,fs⟩ := c; cases fs <;> rfl
    | nil => obtain ⟨_,fs⟩ := c; cases fs <;> rfl

theorem erased (D : Family d) : (family f D).erasedOK = D.erasedOK := by
  simp only [Family.erasedOK,rules,List.all_map,Function.comp_def,singleton]
  rfl

theorem context (p : Parameters d k) (Γ : Context d) :
    (params f p).context (fun i => (Γ i).levels f) = fun i => ((p.context Γ) i).levels f := by
  induction p with
  | nil => rfl
  | snoc p a ih =>
    rw [params,Parameters.context,ih,Parameters.context]
    funext i
    cases i using Fin.cases <;> simp only [Context.push,Slot.cons_zero,Slot.cons_succ,weaken]

theorem small (D : Family d) (Γ : Context d) :
    (family f D).small (fun i => (Γ i).levels f) =
      D.ctors.all fun c => decide
        (Literal.infer (fun i => (D.params.context Γ i).levels f) ((D.constructorBody c).levels f)
          = some (.univ (f D.universeLevel))) := by
  cases D with
  | mk key k p i u cs r l more =>
    cases i <;> simp only [Family.small,family,List.all_map,Function.comp_def,
      context,Family.constructorBody,ctor,body,head] <;> rfl

theorem group (D : Family d) : (family f D).group = D.group := by
  cases D with
  | mk key k p i u cs r l more =>
    cases i <;> simp only [family,Family.group,Family.recursive,List.any_map,List.length_map,
      Function.comp_def,ctor,recursive] <;> rfl

theorem find (ds : Families d) (j : Fin d) :
    Dispatch.find (table f ds) j = (Dispatch.find ds j).map (rule f) := by
  have hs : (table f ds).flatMap Family.rules = (ds.flatMap Family.rules).map (rule f) := by
    simp only [table,List.flatMap_map,List.map_flatMap,rules]
  rw [Dispatch.find,hs,List.find?_map]
  rfl

theorem scan (ds : Families d) (t : Term (d+n)) :
    Usage.scan (n := n) (table f ds).signature (t.levels f) = Usage.scan (n := n) ds.signature t := by
  have choice (i : Fin d) : (table f ds).signature.choice i = ds.signature.choice i := by
    simp only [Families.signature,find]
    cases Dispatch.find ds i <;> simp only [Option.map,Option.bind,rule,group]
  induction n, t using Usage.scan.induct with
  | case1 n i =>
    rw [Term.levels,Usage.scan,Usage.scan]
    have start : Usage.start (n := n) (table f ds).signature = Usage.start (n := n) ds.signature := by
      funext c
      rw [Usage.start,choice,Usage.start]
    rw [start]
  | _ => simp only [Term.levels,Usage.scan, *]
end Linea.Core.Specialize
