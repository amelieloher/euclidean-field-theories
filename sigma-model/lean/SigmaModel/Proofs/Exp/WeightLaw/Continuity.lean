module

public import SigmaModel.Statements.Exp.WeightContinuity

/-! # WeightContinuity (L7055–L7059, L7073–L7092)

The assembly of the mixed-domain, sampling-law and factor estimates.
-/

public section

namespace SigmaModel

theorem WeightContinuity.proof_of (hMixed : WeightMixedDomain.Stmt)
    (hLaw : WeightLawContinuity.Stmt) (hFactor : WeightFactorContinuity.Stmt) :
    WeightContinuity.Stmt :=
  weightContinuity hMixed hLaw hFactor

end SigmaModel
