module

public import SigmaModel.Statements.Pred.MatrixFacts
public import SigmaModel.Proofs.Pred.Matrices.PlaneBound
import SigmaModel.Proofs.Tools.EdgeSide.KernelDifference

/-! CutPlaneResolventIdentity, P2:L3240, L3288. -/

public section

namespace SigmaModel

open SigmaModel.Pred ObsFold Tools.EdgeSide PredMatrices

theorem CutPlaneResolventIdentity.proof : CutPlaneResolventIdentity.Stmt := by
  intro a B ha hB A A' C C' h hAC hAC'
  have hA : AbsBound A := absBound_of_exp ha hB.le (h A (by simp))
  have hA' : AbsBound A' := absBound_of_exp ha hB.le (h A' (by simp))
  have hC : AbsBound C := absBound_of_exp ha hB.le (h C (by simp))
  have hC' : AbsBound C' := absBound_of_exp ha hB.le (h C' (by simp))
  have h1 : kerMul C A = kerOne := funext fun x => funext fun y => (hAC x y).2.tsum_eq
  have h2 : kerMul A' C' = kerOne := funext fun x => funext fun y => (hAC' x y).1.tsum_eq
  change C - C' = kerMul (kerMul C (fun x y => A' x y - A x y)) C'
  rw [← kerMul_sub_right hC hA' hA, ← kerMul_sub_left (hC.mul hA').2 (hC.mul hA).2 hC',
    kerMul_assoc hC hA' hC', h1, h2, kerMul_one_left, kerMul_one_right]
  rfl

end SigmaModel
