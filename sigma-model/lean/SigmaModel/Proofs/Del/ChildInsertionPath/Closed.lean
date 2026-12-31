module

public import SigmaModel.Proofs.Del.ChildInsertionPath.Proof
public import SigmaModel.Proofs.Del.CompactProfile.Proof

/-!
# DelChildInsertionPath with its input, P2:L4012–4049

The energy of one exact insertion (`DelCompactProfileEnergy.proof`) is supplied to the path
construction.
-/

public section

namespace SigmaModel

theorem DelChildInsertionPath.proof : DelChildInsertionPath.Stmt :=
  DelChildInsertionPath.proof_of DelCompactProfileEnergy.proof

end SigmaModel
