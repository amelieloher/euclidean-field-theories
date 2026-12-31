module

public import SigmaModel.Statements.Spin.Assembly
public import SigmaModel.Proofs.Model.Norm.HarmonicNorm

/-!
# Descendant mean lengths
p.spin.means/i, L3608–L3612 and L3629–L3630.
-/

public section

namespace SigmaModel

theorem SpinMeanCloseness.proof_of (h : SpinMeanAxisMoments.Stmt) :
    SpinMeanCloseness.Stmt :=
  spin_mean_closeness_assembly h HarmonicNorm.proof

end SigmaModel
