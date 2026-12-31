module

public import SigmaModel.Statements.JoinCont.PathAssembly

/-! # Path operations of the continuum joining lemma, P2:L4156–4160, L4500–4519

Targets `JoinContHomotopyCalculus`, `JoinContHomotopyTrans` and `JoinContChainExtend`. The
proofs are in `SigmaModel/Statements/JoinCont/PathAssembly.lean`.
-/

public section

namespace SigmaModel

/-- Reversal of a homotopy and monotonicity in the support set and the energy bound. -/
theorem JoinContHomotopyCalculus.proof : JoinContHomotopyCalculus.Stmt :=
  joinContHomotopyCalculus

/-- Concatenation of two homotopies, P2:L4156–4160. -/
theorem JoinContHomotopyTrans.proof : JoinContHomotopyTrans.Stmt :=
  joinContHomotopyTrans

/-- Extension of a chain to a larger disk, P2:L4500–4519. -/
theorem JoinContChainExtend.proof : JoinContChainExtend.Stmt :=
  joinContChainExtend

end SigmaModel
