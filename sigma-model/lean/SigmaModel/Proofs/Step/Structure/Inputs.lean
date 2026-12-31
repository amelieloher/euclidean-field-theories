module

public import SigmaModel.Proofs.Step.RestoreBounds.Tests
public import SigmaModel.Statements.Step.RestoreParts
public import SigmaModel.Proofs.Step.NominalFold.ScaleInput

/-! Strength and radius before restoration (L2116–L2128). -/

public section

namespace SigmaModel.StepRestoration

open RestoreBoundsAux

/-- The raw jet bound already suffices to keep the restored strength in the disk. -/
theorem strength_guard {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {X : StepData}
    (R : Restoration 𝕜 n) {r : ℕ} (hr : 2 ≤ r)
    (hL : X.IsLarge 4 (65536 : ℝ)) (hb : R.b = X.b) (hu : R.u = X.u')
    (hraw : R.raw.IsRegular Periods.plane r R.M R.u 0 (X.eps ^ (1 / 4 : ℝ))) :
    ‖R.strength - (R.b : 𝕜)‖ ≤ R.b / 4 := by
  have hup := hL.ratioU.1.trans_le hL.ratioU.2.1
  have h := (tests_budget R hr (hu ▸ hup) le_rfl
    ((TermFamily.isRegular_iff _).mp hraw).2.1 hraw.bound 0 0).2
  change R.u ^ 2 * ‖R.shift‖ ≤ X.eps ^ (1 / 4 : ℝ) at h
  have hbu := hL.strength_mul_threshold_sq
  have hsmall := hL.quarter (m := 1) (t := 16) (by norm_num) (by norm_num)
  have he0 := Real.rpow_nonneg hL.normal.eps_pos.le (1 / 4 : ℝ)
  have he : 16 * X.eps ^ (1 / 4 : ℝ) ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) hL.normal.big).trans (by simpa using hsmall)
  have hb0 : 0 ≤ X.b := zero_le_one.trans hL.normal.strength
  rw [hu] at h
  have hshift : ‖R.shift‖ ≤ X.b / 4 := calc
    _ ≤ (4 * X.b * X.u' ^ 2) * ‖R.shift‖ := by
      simpa using mul_le_mul_of_nonneg_right hbu (norm_nonneg R.shift)
    _ = 4 * X.b * (X.u' ^ 2 * ‖R.shift‖) := by ring
    _ ≤ 4 * X.b * X.eps ^ (1 / 4 : ℝ) := by
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ X.b / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right he hb0]
  simpa [Restoration.strength, add_comm (R.b : 𝕜), hb] using hshift

end SigmaModel.StepRestoration
