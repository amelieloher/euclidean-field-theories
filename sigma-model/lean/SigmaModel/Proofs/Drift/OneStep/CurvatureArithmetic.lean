module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Combining the two-insertion constants

L2406–L2408, L2418. A common constant bounds the two-insertion
term and the coefficient of its input difference.
-/

public section

namespace SigmaModel.DriftMapOneStepBounds

@[expose] def curvatureConstant (M B D W : ℝ) : ℝ :=
  1+W*(M^3*B^2+3*M^4*B^2*D+2*M^3*B*D)

theorem curvatureConstant_pos {M B D W : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hD : 0 ≤ D) (hW : 0 ≤ W) :
    0 < curvatureConstant M B D W := by
  unfold curvatureConstant
  positivity

theorem curvatureConstant_upper {M B D W : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hD : 0 ≤ D) (hW : 0 ≤ W) :
    W*(M^3*B^2) ≤ curvatureConstant M B D W := by
  unfold curvatureConstant
  nlinarith [mul_nonneg hW (show 0 ≤ 3*M^4*B^2*D+2*M^3*B*D by positivity)]

theorem curvatureConstant_difference {M B D W E N : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hE : 0 ≤ E) (hN : 0 ≤ N) :
    W*(3*M^4*B^2*D*E+2*M^3*B*D*N) ≤ curvatureConstant M B D W*(E+N) := by
  unfold curvatureConstant
  nlinarith [mul_nonneg (show 0 ≤ W*(M^3*B^2+2*M^3*B*D) by positivity) hE,
    mul_nonneg (show 0 ≤ W*(M^3*B^2+3*M^4*B^2*D) by positivity) hN]

end SigmaModel.DriftMapOneStepBounds
