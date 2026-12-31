module
public import SigmaModel.Proofs.Pred.FinitePrecision.EqualGeometry
public import SigmaModel.Proofs.Pred.FinitePrecision.EqualOperators
public import SigmaModel.Proofs.Drift.FiniteSide.Grid

/-! CutEqualGrid, P2:L2998–3006, L3240–3247, L3477–3481. -/

public section

namespace SigmaModel
open Compact PredFinite

theorem CutEqualGrid.proof : CutEqualGrid.Stmt := by
  intro φ hφ g hg hL hr
  have hi := liftIndex_eq φ g hg hr
  have hq := equal_liftQ hg hr φ
  refine ⟨hi,hq,equal_precision hi hq,equal_Q hg hr φ,?_⟩
  obtain ⟨D,hD⟩ := DriftFiniteSide.ordinary_grid_regular hφ (by omega : 8 ≤ g.L)
  intro κ C hκ hC
  exact equal_covariance hD hi hq hκ hC

end SigmaModel
