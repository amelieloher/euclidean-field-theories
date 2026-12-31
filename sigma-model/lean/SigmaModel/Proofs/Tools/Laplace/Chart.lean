module

public import SigmaModel.Proofs.Drift.TorusIntegrals.Integral

/-!
The clipped radial chart is smooth globally and agrees with the graph chart
near zero (L2188–L2199). Use the scaled support estimate when applying the
Laplace expansion to a pinned torus; the chart measure and phase identities
are already in `DriftTorus` (L2217, L2458–L2463).
-/

public section

open MeasureTheory Set
namespace SigmaModel.Tools

open DriftTorus

noncomputable section

/-- Smoothly clip the squared radius, preserving all radii squared at most one quarter. -/
@[expose] def clippedRadiusSq (x : ℝ) : ℝ := x * Real.smoothTransition (2 - 4*x)

/-- The clipped squared radius agrees with the original radius near zero. -/
theorem clippedRadiusSq_eq {x : ℝ} (hx : x ≤ 1/4) : clippedRadiusSq x = x := by
  rw [clippedRadiusSq, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The clipped squared radius is strictly below one. -/
theorem clippedRadiusSq_lt (x : ℝ) : clippedRadiusSq x < 1 := by
  unfold clippedRadiusSq
  by_cases hx : x ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (Real.smoothTransition.nonneg _)).trans_lt one_pos
  by_cases hy : x < 1/2
  · exact (mul_le_of_le_one_right (le_of_not_ge hx) (Real.smoothTransition.le_one _)).trans_lt
      (hy.trans (by norm_num))
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    norm_num

/-- The clipped squared radius is smooth to arbitrary order. -/
theorem clippedRadiusSq_smooth {r : ℕ∞} : ContDiff ℝ r clippedRadiusSq :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- Positive smooth radial height for the clipped sphere chart. -/
@[expose] def clippedHeight (x : ℝ) := √(1 - clippedRadiusSq x)

/-- The clipped height is smooth to arbitrary order. -/
theorem clippedHeight_smooth {r : ℕ∞} : ContDiff ℝ r clippedHeight :=
  (contDiff_const.sub clippedRadiusSq_smooth).sqrt
    (fun x => (sub_pos.mpr (clippedRadiusSq_lt x)).ne')

/-- The clipped height agrees with the graph chart near zero. -/
theorem clippedHeight_eq {x : ℝ} (hx : x ≤ 1/4) :
    clippedHeight x = √(1 - x) := by
  rw [clippedHeight, clippedRadiusSq_eq hx]

end
end SigmaModel.Tools
