module

public import SigmaModel.Proofs.Range.BondMoments.MomentEstimate
public import SigmaModel.Proofs.Mass.MeanChord.Closed.MassLocalMeanChord
public import SigmaModel.Proofs.Excess.Window.Closed.CountWindow

/-! RelaxBondMoments, P2:L6381–6384, using L6243–6269 and the uniform count window. -/

public section

namespace SigmaModel

theorem RelaxBondMoments.proof : RelaxBondMoments.Stmt :=
  RelaxBondMoments.from_mean_chord MassLocalMeanChord.proof CountWindow.proof

end SigmaModel
