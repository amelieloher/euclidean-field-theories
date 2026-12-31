module

public import SigmaModel.Statements.FormCalc.Assembly
public import SigmaModel.Proofs.FormCalc.Divergence.RotationDivergence
public import SigmaModel.Proofs.FormCalc.Divergence.SitePairBounds
public import SigmaModel.Proofs.FormCalc.Response.Graph
public import SigmaModel.Proofs.FormCalc.ScoreLower.Proof
public import SigmaModel.Proofs.FormCalc.ScoreUpper.Proof
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex

/-!
# Score bound

Proof of `FormCalc.ScoreBound` by the two trials at L5430–L5474 and L5751–L5768.
-/

public section

namespace SigmaModel

theorem FormCalc.ScoreBound.proof : FormCalc.ScoreBound.Stmt :=
  scoreBound_of FormCalc.RotationDivergence.proof FormCalc.HodgeDifference.proof
    FormCalc.ScoreLower.proof FormCalc.ScoreUpper.proof FormCalc.SitePairBounds.proof
    Bg.ExtGraphComplex.proof

end SigmaModel
