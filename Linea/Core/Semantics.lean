import Linea.Core.Semantics.Soundness
import Linea.Core.Semantics.Extension

/-! The generated graph valuation realizes every admitted table.
GraphReal.typing and GraphReal.images validate typing and substitution.
GraphReal.raw also covers untyped conversion intermediates. No termination
hypothesis is needed for GraphReal.noBottom or GraphReal.observe.
GraphReal.canonicity uses accessibility of the closed datum.
Start in Soundness for open terms and Declarations for GraphReal.real. -/
