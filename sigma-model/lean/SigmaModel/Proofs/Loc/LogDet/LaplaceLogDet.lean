module

public import SigmaModel.Proofs.Loc.LogDet.Bulk
public import SigmaModel.Proofs.Loc.LogDet.FourierProduct
public import SigmaModel.Proofs.Loc.LogDet.ShapeError
public import SigmaModel.Proofs.Loc.LogDet.Trapezoid

/-! `LocLaplaceLogDet.Stmt`, the uniform rectangular Laplacian expansion (L3138-L3150). -/

public section

open Real
open scoped Interval

namespace SigmaModel

theorem LocLaplaceLogDet.proof : LocLaplaceLogDet.Stmt := by
  intro l u hl hlu
  obtain ⟨A, hA, hrate⟩ := LocLogDetStrip.rate_sum_error (hl.trans_le hlu)
  obtain ⟨B, hB, hcorr⟩ := LocLogDetStrip.correction_sum_error hl hlu
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro t w _ _ _ _ ha
  have hw : 0 < w := NeZero.pos w
  have h₁ := hrate t w hw ha.2
  have h₂ := hcorr t w hw ha
  rw [LocLogDetStrip.reducedLog_eq, LocLogDetStrip.averageLog_eq, locRectShape]
  rw [show
    2 * log ↑t + ↑t * (∑ j ∈ Finset.range (w - 1), LocLogDetStrip.rate ((↑j + 1) / ↑w)) +
      2 * (∑ j ∈ Finset.range (w - 1),
        LocLogDetStrip.correction (↑t * LocLogDetStrip.rate ((↑j + 1) / ↑w))) -
      ↑t * ↑w * (∫ s in (0 : ℝ)..1, LocLogDetStrip.rate s) - 2 * log ↑t -
      (-π * (↑t / ↑w) / 3 + 4 * ∑' k, locShapeTerm (↑t / ↑w) k) =
    (↑t * (∑ j ∈ Finset.range (w - 1), LocLogDetStrip.rate ((↑j + 1) / ↑w)) -
      ↑t * ↑w * (∫ s in (0 : ℝ)..1, LocLogDetStrip.rate s) + π * (↑t / ↑w) / 3) +
    (2 * (∑ j ∈ Finset.range (w - 1),
      LocLogDetStrip.correction (↑t * LocLogDetStrip.rate ((↑j + 1) / ↑w))) -
      4 * ∑' k, locShapeTerm (↑t / ↑w) k) by ring]
  rw [add_div]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end SigmaModel