import Linea.Core.Replay
import Linea.Core.Syntax

/-! Scoped witnesses for the checker to replay. -/
namespace Linea.Core.Certificate

/-- Only conversions add terms. Regularity recovers the omitted formation
premises for applications and lambda bodies in a valid context. -/
inductive Plan (d : Nat) : Nat → Type where
  | atom {n : Nat} : Plan d n
  | pi {n : Nat} : Plan d n → Plan d (n+1) → Plan d n
  | lam {n : Nat} : Plan d n → Plan d (n+1) → Plan d n
  | app {n : Nat} : Plan d n → Plan d n → Plan d n
  | cast {n : Nat} : Term (d+n) → Replay.Witness → Plan d n → Plan d n → Plan d n

/-- One plan per local annotation, scoped over earlier entries. -/
inductive Outline (d : Nat) : Nat → Type where
  | empty : Outline d 0
  | push {n : Nat} : Outline d n → Plan d n → Outline d (n+1)

end Linea.Core.Certificate
