module

public import SigmaModel.Proofs.Cal.Support.Step
public import SigmaModel.Proofs.Tilt.GrowthMeans.Proof
public import SigmaModel.Proofs.Tilt.GrowthVariance.Main
public import SigmaModel.Proofs.Tilt.MeansStep

/-! `TiltGrowthStep.Stmt`: the inputs of `TiltGrowthStep.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltGrowthStep.Stmt` without open inputs. -/
theorem TiltGrowthStep.proof : TiltGrowthStep.Stmt :=
  TiltGrowthStep.proof_of
    SigmaModel.TiltGrowthMeans.proof
    SigmaModel.TiltGrowthVariance.proof
    SigmaModel.CalReverseStepSupport.proof

end SigmaModel
