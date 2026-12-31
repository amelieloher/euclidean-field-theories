module

public import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# Local disk bound for the rectangle estimate (P2:L5280)
-/

public section

open Set Metric

namespace SigmaModel.EntropyRectangle

/-- A half-radius step of Borel–Carathéodory, including zero upper bound. -/
theorem disk_step {F : ℂ → ℂ} {c z : ℂ} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hf : DifferentiableOn ℂ F (ball c R))
    (hb : ∀ w ∈ ball c R, (F w).re ≤ B) (hz : ‖z - c‖ ≤ R / 2) :
    ‖F z‖ ≤ 2 * B + 3 * ‖F c‖ := by
  let G : ℂ → ℂ := fun w => F (w + c)
  have hm : ∀ w ∈ ball (0 : ℂ) R, w + c ∈ ball c R := by
    intro w hw
    simpa [mem_ball, dist_eq_norm] using hw
  have hg : DifferentiableOn ℂ G (ball 0 R) :=
    hf.comp (differentiable_id.add_const c).differentiableOn hm
  have hzt : ‖z - c‖ < R := by linarith
  have hden : 0 < R - ‖z - c‖ := sub_pos.mpr hzt
  apply le_of_forall_gt_imp_ge_of_dense
  intro A hA
  let M := B + (A - (2 * B + 3 * ‖F c‖)) / 2
  have hMB : B < M := by dsimp [M]; linarith
  have hM := hB.trans_lt hMB
  have hgb : MapsTo G (ball 0 R) {w | w.re ≤ M} :=
    fun w hw => (hb _ (hm w hw)).trans hMB.le
  have h := Complex.borelCaratheodory hM hg hgb hR
    (mem_ball_zero_iff.mpr hzt)
  simp only [G, sub_add_cancel, zero_add] at h
  have h1 : 2 * M * ‖z - c‖ / (R - ‖z - c‖) ≤ 2 * M := by
    rw [div_le_iff₀ hden]
    nlinarith
  have h2 : ‖F c‖ * (R + ‖z - c‖) / (R - ‖z - c‖) ≤ 3 * ‖F c‖ := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg (norm_nonneg (F c)) (show 0 ≤ R - 2 * ‖z - c‖ by linarith)]
  calc
    ‖F z‖ ≤ 2 * M + 3 * ‖F c‖ := by linarith
    _ = A := by dsimp [M]; ring

end SigmaModel.EntropyRectangle
