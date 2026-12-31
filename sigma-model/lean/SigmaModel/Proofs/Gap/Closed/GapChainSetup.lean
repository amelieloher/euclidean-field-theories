module

public import SigmaModel.Proofs.Gap.Setup
public import SigmaModel.Proofs.Stiff.Assembled.Closed.CompactStiffness

/-! `GapChainSetup.Stmt`: the inputs of `GapChainSetup.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapChainSetup.Stmt` without open inputs. -/
theorem GapChainSetup.proof : GapChainSetup.Stmt :=
  GapChainSetup.proof_of
    SigmaModel.CompactStiffness.proof

end SigmaModel
