module

public import SigmaModel.Proofs.Range.BondMoments.Moments
public import SigmaModel.Proofs.Range.BondMoments.EnergyEstimate

/-! RelaxBondTestEnergy, P2:L6379–6389. -/

public section

namespace SigmaModel

theorem RelaxBondTestEnergy.proof : RelaxBondTestEnergy.Stmt :=
  RelaxBondTestEnergy.from_moments RelaxBondMoments.proof

end SigmaModel
