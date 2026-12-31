module

public import SigmaModel.Statements.Step.Poly

/-!
# The invariant box and mixed-symmetry comparison

Targets: `FormalBoxWithComparison` and `FormalBox` (paper, L1943, L1986,
L6823–L6857). The checked assemblies transfer the same-group box and the
arbitrary-bound comparison using equality of the two symmetry averages.
-/

public section

namespace SigmaModel

theorem FormalBoxWithComparison.proof_of (h : FormalBoxSame.Stmt) (h' : FormalAverage.Stmt) :
    FormalBoxWithComparison.Stmt :=
  formalBoxWithComparison h h'

theorem FormalBox.proof_of (h : FormalBoxSame.Stmt) (h' : FormalAverage.Stmt) :
    FormalBox.Stmt :=
  formalBox h h'

end SigmaModel
