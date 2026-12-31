module

public import KPZ.Statements.Sec11.PrelimitKernel
import KPZ.Proofs.Sec11.Derivative.Heat
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Sanity
import KPZ.Proofs.Common.GaussianKernels

/-! # A parabolic upper bound on the Gaussian convolution error -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- A linear box envelope is absorbed by the heat parabola, uniformly along either
coordinate when the other is held fixed. -/
public theorem parabolic_axis_bound {g : Plane → ℝ} {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ)
    (x y : Plane) (hg : ∀ z, |g z| ≤ D * (1 + ‖x‖ + ‖z‖)) :
    ∀ z, (g z - ‖z - x‖ ^ 2 / (2 * τ)) - (g y - ‖y - x‖ ^ 2 / (2 * τ)) ≤
      D * (2 + 3 * ‖x‖ + ‖y‖) + (τ * D ^ 2 / 2) + ‖y - x‖ ^ 2 / (2 * τ) := by
  intro z
  have hn : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z - x) x
  have h₁ := (le_abs_self (g z)).trans ((hg z).trans (mul_le_mul_of_nonneg_left
    (by linarith : 1 + ‖x‖ + ‖z‖ ≤ 1 + ‖x‖ + (‖z - x‖ + ‖x‖)) hD))
  have h₂ := (neg_le_abs (g y)).trans (hg y)
  have h₃ : D * ‖z - x‖ - ‖z - x‖ ^ 2 / (2 * τ) ≤ τ * D ^ 2 / 2 := by
    have hh : D * ‖z - x‖ ≤ τ * D ^ 2 / 2 + ‖z - x‖ ^ 2 / (2 * τ) := by
      have he : τ * D ^ 2 / 2 + ‖z - x‖ ^ 2 / (2 * τ) =
          (τ ^ 2 * D ^ 2 + ‖z - x‖ ^ 2) / (2 * τ) := by field_simp
      rw [he, le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (‖z - x‖ - τ * D)]
    linarith only [hh]
  linarith only [h₁, h₂, h₃]

/-- At scale `R² = T A`, the logarithm of the unit heat convolution is close to
the initial value when the rescaled free height has a small local oscillation and
a uniform global upper bound relative to that value. -/
public theorem rescaled_heat_log_error {f : Plane → ℝ} (hf : Measurable f) (y : Plane)
    {A T R δ ε B : ℝ} (hA : 0 < A) (hR : 0 < R) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hRT : R ^ 2 = T * A)
    (hloc : ∀ z ∈ Metric.ball y δ, |f (R • z) - f (R • y)| ≤ A * ε)
    (hglobal : ∀ z : Plane, f (R • z) - f (R • y) ≤ A * B)
    (hball : 2 * Real.exp (-(T * A * δ ^ 2) / 4) ≤ 1 / 2)
    (htail : 2 * Real.exp (A * B - T * A * δ ^ 2 / 4) ≤ 1) :
    |Real.log (∫⁻ z, ENNReal.ofReal (heatKernel 1 (R • y - z)) *
      ENNReal.ofReal (Real.exp (f z))).toReal - f (R • y)| ≤ A * ε + Real.log 2 := by
  have hsq : (R * δ) ^ 2 = T * A * δ ^ 2 := by rw [mul_pow, hRT]
  have hinj (z : Plane) : R • (R⁻¹ • z) = z := by
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  apply unit_heat_log_error hf (R • y) (mul_nonneg hR.le hδ) (mul_nonneg hA.le hε)
    (B := A * B)
  · intro z hz
    rw [← hinj z]
    apply hloc
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have he : R⁻¹ • z - y = R⁻¹ • (z - R • y) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hR).2 (by simpa only [mul_comm δ R] using hz)
  · intro z
    rw [← hinj z]
    exact hglobal _
  · rwa [hsq]
  · rwa [hsq]

/-- The free log kernel equals the original two-ended height plus the heat parabola
in the fixed rescaled units. -/
public theorem prelimit_free_parabolic {η : Mollifier} {Cw : ℝ} (S : KernelScale Cw)
    {τ : ℝ} (hτ : 0 < τ) (hT : 0 < S.T) (s : ℝ) (x y : Plane) (ω : S.Ω) :
    freeHeight η S.d S.v S.ξ s (s + S.T * τ) (S.radius η • x) (S.radius η • y) ω =
      twoEndedHeight η S.d S.v S.ξ s (s + S.T * τ) (S.radius η • x) (S.radius η • y) ω -
        S.size η S.T * (‖y - x‖ ^ 2 / (2 * τ)) - Real.log (2 * Real.pi * (S.T * τ)) := by
  let A := S.size η S.T
  let R := S.radius η
  have hA : 0 < A := zero_lt_one.trans_le
    (one_le_twoEndedGrowthSize η S.v S.Pp S.d S.ξp S.T)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR₂ : R ^ 2 = S.T * A := Real.sq_sqrt (mul_nonneg hT.le hA.le)
  unfold freeHeight
  rw [add_sub_cancel_left, KPZ.log_heatKernel (mul_pos hT hτ), ← smul_sub, norm_smul,
    Real.norm_of_nonneg hR, mul_pow, hR₂]
  rw [show S.T * A * ‖y - x‖ ^ 2 / (2 * (S.T * τ)) = A * (‖y - x‖ ^ 2 / (2 * τ)) by
    field_simp]
  dsimp only [A]
  ring

end KPZ.DerivativeProof
