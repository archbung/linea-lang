/-! Finite witnesses for conversion. The two paths may meet before normal form. -/
namespace Linea.Core.Replay

/-- Left selects the domain or function. Right enters a binder or selects the argument. -/
inductive Address where
  | beta
  | iota
  | left (next : Address)
  | right (next : Address)

structure Witness where
  lhs : List Address
  rhs : List Address

end Linea.Core.Replay
