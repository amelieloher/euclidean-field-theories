module

public import KPZ.Defs.Noise
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The white-noise isometry and its orthogonal coordinates -/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.Noise

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)

include hξ in
theorem measurable_eval (h : NoiseSpace l) : Measurable (ξ h) :=
  hξ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

include hξ in
theorem memLp_eval (h : NoiseSpace l) : MemLp (ξ h) 2 P :=
  (hξ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two

private def toL2 (h : NoiseSpace l) : Lp ℝ 2 P := (memLp_eval hξ h).toLp (ξ h)

private theorem inner_toL2 (h k : NoiseSpace l) :
    ⟪toL2 hξ h, toL2 hξ k⟫_ℝ = ⟪h, k⟫_ℝ := by
  rw [← hξ.integral_mul, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_eval hξ h).coeFn_toLp, (memLp_eval hξ k).coeFn_toLp]
    with ω hω kω
  change toL2 hξ k ω * toL2 hξ h ω = ξ h ω * ξ k ω
  rw [show toL2 hξ h ω = ξ h ω from hω, show toL2 hξ k ω = ξ k ω from kω, mul_comm]

/-- Covariance identifies white noise with a linear isometry into the space of
square-integrable random variables. -/
def whiteNoiseToL2 : NoiseSpace l →ₗᵢ[ℝ] Lp ℝ 2 P where
  toFun := toL2 hξ
  map_add' h k := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hs : ‖toL2 hξ (h + k) - (toL2 hξ h + toL2 hξ k)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_add_sq_real]
      simp only [← real_inner_self_eq_norm_sq, inner_add_right, inner_toL2,
        inner_add_left]
      rw [real_inner_comm k h]
      ring
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hs
  map_smul' a h := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hs : ‖toL2 hξ (a • h) - a • toL2 hξ h‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real]
      simp only [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
        inner_toL2]
      ring
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hs
  norm_map' h := by
    change ‖toL2 hξ h‖ = ‖h‖
    have hs : ‖toL2 hξ h‖ ^ 2 = ‖h‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_toL2]
    nlinarith [norm_nonneg (toL2 hξ h), norm_nonneg h]

theorem whiteNoiseToL2_ae_eval (h : NoiseSpace l) : ⇑(whiteNoiseToL2 hξ h) =ᵐ[P] ξ h :=
  (memLp_eval hξ h).coeFn_toLp

include hξ in
/-- White-noise coordinates along any orthogonal sequence are mutually independent,
including when some coordinates have variance zero. -/
theorem iIndepFun_whiteNoiseCoordinates [IsProbabilityMeasure P] (e : ℕ → NoiseSpace l)
    (he : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0) : iIndepFun (ξ ∘ e) P := by
  rw [iIndepFun_iff_finset]
  intro s
  have hg := (hξ.isGaussianProcess.comp_right e).hasGaussianLaw s
  apply hg.iIndepFun_of_covariance_eq_zero
  intro i j hij
  change cov[ξ (e i), ξ (e j); P] = 0
  rw [covariance_eq_sub (memLp_eval hξ _) (memLp_eval hξ _), hξ.integral_eq_zero,
    zero_mul, sub_zero]
  exact (hξ.integral_mul _ _).trans (he (Subtype.val_injective.ne hij))

end KPZ.Foundations.Noise
