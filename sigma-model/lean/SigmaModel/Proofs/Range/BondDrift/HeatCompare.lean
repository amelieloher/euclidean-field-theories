module

public import SigmaModel.Proofs.Range.BondDrift.HeatEstimate
public import SigmaModel.Proofs.Range.BondMoments.Moments

/-! # RelaxBondHeatCompare (P2:L6421–6425).
The uniform moment input and the heat residual estimate.
-/

public section

namespace SigmaModel

theorem RelaxBondHeatCompare.proof : RelaxBondHeatCompare.Stmt :=
  BondDrift.heat_compare_of_moments RelaxBondMoments.proof

end SigmaModel
