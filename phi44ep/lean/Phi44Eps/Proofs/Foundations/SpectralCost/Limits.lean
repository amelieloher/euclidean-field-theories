module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Limits of the multipliers of the resolvent

Let `σ` be a finite measure on `[0,∞)`. As `κ → ∞` the integrals of `κ²u/(u+κ)²` are bounded if and only if the first moment of `σ` is finite, and then they converge to it; as `κ ↓ 0` the integrals of
`(κ/(u+κ))²` converge to `σ({0})`; and the integral of `u⁻¹` in `[0,∞]` is controlled by those of `(u+κ)⁻¹`. These are the limits behind e.vol.spectral and the formula for the cost (paper, lines 5737, 6250).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace Phi44Eps.Proofs.SpectralCost

variable {σ : Measure ℝ}

theorem ae_nonneg_of_support (hσ : σ (Iio 0) = 0) : ∀ᵐ u ∂σ, 0 ≤ u := by
  refine ae_iff.2 ?_
  simp only [not_le]
  exact hσ

/-- The rates which tend to infinity. -/
theorem tendsto_rate_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- The multiplier of the energy converges to `u` as the rate tends to infinity. -/
theorem tendsto_energy_multiplier {u : ℝ} (hu : 0 ≤ u) : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * u / (u + ((n : ℝ) + 1)) ^ 2) atTop (𝓝 u) := by
  have h₁ : Tendsto (fun n : ℕ => (1 + u * ((n : ℝ) + 1)⁻¹)⁻¹ ^ 2 * u) atTop (𝓝 ((1 + u * 0)⁻¹ ^ 2 * u)) := by
    refine Tendsto.mul_const _ (((tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp tendsto_rate_atTop).const_mul u)).inv₀ (by simp)).pow 2)
  simp only [mul_zero, add_zero, inv_one, one_pow, one_mul] at h₁
  refine h₁.congr fun n => ?_
  have h₂ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h₃ : 0 < u + ((n : ℝ) + 1) := by positivity
  field_simp
  ring

theorem energy_multiplier_nonneg {u : ℝ} (hu : 0 ≤ u) (κ : ℝ) : 0 ≤ κ ^ 2 * u / (u + κ) ^ 2 := by positivity

theorem energy_multiplier_le {u κ : ℝ} (hu : 0 ≤ u) (hκ : 0 < κ) : κ ^ 2 * u / (u + κ) ^ 2 ≤ u := by
  have h : 0 < u + κ := by positivity
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ.le (by linarith only [hu]) 2) hu

/-- The multiplier of the energy is integrable at every fixed rate. -/
theorem integrable_energy_multiplier [IsFiniteMeasure σ] (hσ : σ (Iio 0) = 0) {κ : ℝ} (hκ : 0 < κ) : Integrable (fun u => κ ^ 2 * u / (u + κ) ^ 2) σ := by
  refine (integrable_const κ).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_nonneg_of_support hσ] with u hu
  rw [Real.norm_of_nonneg (energy_multiplier_nonneg hu κ), div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg hκ.le (sq_nonneg u), mul_nonneg (sq_nonneg κ) hu, pow_pos hκ 3]

theorem integrable_inv_add [IsFiniteMeasure σ] (hσ : σ (Iio 0) = 0) {κ : ℝ} (hκ : 0 < κ) : Integrable (fun u => (u + κ)⁻¹) σ := by
  refine (integrable_const κ⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_nonneg_of_support hσ] with u hu
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ hκ (by linarith only [hu])

/-- The squares of the multipliers of the resolvent. -/
theorem integral_sq_multiplier [IsFiniteMeasure σ] (hσ : σ (Iio 0) = 0) {κ : ℝ} (hκ : 0 < κ) :
    ∫ u, (κ / (u + κ)) ^ 2 ∂σ = ∫ u, κ / (u + κ) ∂σ - κ⁻¹ * ∫ u, κ ^ 2 * u / (u + κ) ^ 2 ∂σ := by
  have h₁ : Integrable (fun u => κ / (u + κ)) σ := by
    simpa only [div_eq_mul_inv] using (integrable_inv_add hσ hκ).const_mul κ
  rw [← integral_const_mul, ← integral_sub h₁ ((integrable_energy_multiplier hσ hκ).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_of_support hσ] with u hu
  have h₂ : 0 < u + κ := by positivity
  field_simp
  ring

/-- Bounded energies of the resolvents give a finite first moment. -/
theorem integrable_id_of_bound [IsFiniteMeasure σ] (hσ : σ (Iio 0) = 0) {M : ℝ} (hM : ∀ n : ℕ, ∫ u, ((n : ℝ) + 1) ^ 2 * u / (u + ((n : ℝ) + 1)) ^ 2 ∂σ ≤ M) : Integrable (fun u : ℝ => u) σ := by
  have h₀ := ae_nonneg_of_support hσ
  have h₁ : ∫⁻ u, ENNReal.ofReal u ∂σ ≤ ENNReal.ofReal M := by
    have h₂ : ∫⁻ u, ENNReal.ofReal u ∂σ = ∫⁻ u, liminf (fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) ^ 2 * u / (u + ((n : ℝ) + 1)) ^ 2)) atTop ∂σ := by
      refine lintegral_congr_ae ?_
      filter_upwards [h₀] with u hu
      exact (ENNReal.tendsto_ofReal (tendsto_energy_multiplier hu)).liminf_eq.symm
    rw [h₂]
    refine (lintegral_liminf_le fun n => by fun_prop).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_energy_multiplier hσ (by positivity)) (h₀.mono fun u hu => energy_multiplier_nonneg hu _)]
    exact ENNReal.ofReal_le_ofReal (hM n)
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal h₀]
  exact h₁.trans_lt ENNReal.ofReal_lt_top

/-- The energies of the resolvents converge to the first moment, if it is finite. -/
theorem tendsto_integral_energy (hσ : σ (Iio 0) = 0) (h : Integrable (fun u : ℝ => u) σ) :
    Tendsto (fun n : ℕ => ∫ u, ((n : ℝ) + 1) ^ 2 * u / (u + ((n : ℝ) + 1)) ^ 2 ∂σ) atTop (𝓝 (∫ u, u ∂σ)) := by
  refine tendsto_integral_of_dominated_convergence (fun u => u) (fun n => Measurable.aestronglyMeasurable (by fun_prop)) h (fun n => ?_) ?_
  · filter_upwards [ae_nonneg_of_support hσ] with u hu
    rw [Real.norm_of_nonneg (energy_multiplier_nonneg hu _)]
    exact energy_multiplier_le hu (by positivity)
  · filter_upwards [ae_nonneg_of_support hσ] with u hu
    exact tendsto_energy_multiplier hu

/-- As the rate tends to zero, the norm of the resolvent converges to the mass of the point `0`. -/
theorem tendsto_integral_mass [IsFiniteMeasure σ] (hσ : σ (Iio 0) = 0) :
    Tendsto (fun n : ℕ => ∫ u, (((n : ℝ) + 1)⁻¹ / (u + ((n : ℝ) + 1)⁻¹)) ^ 2 ∂σ) atTop (𝓝 (σ.real {0})) := by
  have h₁ : σ.real {0} = ∫ u, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) u ∂σ := by
    rw [integral_indicator_const _ (measurableSet_singleton 0), smul_eq_mul, mul_one]
  rw [h₁]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => Measurable.aestronglyMeasurable (by fun_prop)) (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [ae_nonneg_of_support hσ] with u hu
    have h₂ : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith only [hu]))
  · filter_upwards [ae_nonneg_of_support hσ] with u hu
    have h₂ : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_rate_atTop
    rcases hu.eq_or_lt with rfl | hu
    · rw [indicator_of_mem (mem_singleton _)]
      refine tendsto_const_nhds.congr fun n => ?_
      have h₃ : ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity
      rw [zero_add, div_self h₃, one_pow]
    · rw [indicator_of_notMem (by simpa using hu.ne')]
      have h₃ := (h₂.div (h₂.const_add u) (by simpa using hu.ne')).pow 2
      simpa using h₃

/-- The integral of `u⁻¹` is at most the bound of the integrals of `(u+κ)⁻¹`. -/
theorem lintegral_inv_le [IsFiniteMeasure σ] (hσ : σ (Iio 0) = 0) {S : ℝ} (hS : ∀ n : ℕ, ∫ u, (u + ((n : ℝ) + 1)⁻¹)⁻¹ ∂σ ≤ S) : ∫⁻ u, (ENNReal.ofReal u)⁻¹ ∂σ ≤ ENNReal.ofReal S := by
  have h₀ := ae_nonneg_of_support hσ
  have h₂ : ∫⁻ u, (ENNReal.ofReal u)⁻¹ ∂σ = ∫⁻ u, liminf (fun n : ℕ => (ENNReal.ofReal (u + ((n : ℝ) + 1)⁻¹))⁻¹) atTop ∂σ := by
    refine lintegral_congr fun u => ?_
    have h₃ : Tendsto (fun n : ℕ => u + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (u + 0)) := (tendsto_inv_atTop_zero.comp tendsto_rate_atTop).const_add u
    rw [add_zero] at h₃
    exact (ENNReal.tendsto_ofReal h₃).inv.liminf_eq.symm
  rw [h₂]
  refine (lintegral_liminf_le fun n => by fun_prop).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
  obtain ⟨n, hn⟩ := hb.exists
  have hκ : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  refine hn.trans ?_
  have h₄ : ∫⁻ u, (ENNReal.ofReal (u + ((n : ℝ) + 1)⁻¹))⁻¹ ∂σ = ∫⁻ u, ENNReal.ofReal (u + ((n : ℝ) + 1)⁻¹)⁻¹ ∂σ := by
    refine lintegral_congr_ae ?_
    filter_upwards [h₀] with u hu
    exact (ENNReal.ofReal_inv_of_pos (by positivity)).symm
  rw [h₄, ← ofReal_integral_eq_lintegral_ofReal (integrable_inv_add hσ hκ) (h₀.mono fun u hu => by positivity)]
  exact ENNReal.ofReal_le_ofReal (hS n)

/-- If the integral of `u⁻¹` is finite, the point `0` has no mass. -/
theorem mass_zero_of_lintegral_inv {S : ℝ} (hS : ∫⁻ u, (ENNReal.ofReal u)⁻¹ ∂σ ≤ ENNReal.ofReal S) : σ.real {0} = 0 := by
  have h₁ := ae_lt_top (μ := σ) (f := fun u => (ENNReal.ofReal u)⁻¹) (by fun_prop) (hS.trans_lt ENNReal.ofReal_lt_top).ne
  rw [measureReal_def, measure_mono_null (fun u hu => ?_) (ae_iff.1 h₁), ENNReal.toReal_zero]
  rw [mem_singleton_iff.1 hu]
  simp

/-- The multiplier `u/(u+κ)²` is dominated by `u⁻¹`. -/
theorem integral_flux_le [IsFiniteMeasure σ] (hσ : σ (Iio 0) = 0) {S : ℝ} (hS₀ : 0 ≤ S) (hS : ∫⁻ u, (ENNReal.ofReal u)⁻¹ ∂σ ≤ ENNReal.ofReal S) {κ : ℝ} (hκ : 0 < κ) :
    ∫ u, κ ^ 2 * u / (u + κ) ^ 2 ∂σ ≤ κ ^ 2 * S := by
  have h₀ := ae_nonneg_of_support hσ
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_energy_multiplier hσ hκ) (h₀.mono fun u hu => energy_multiplier_nonneg hu _), ENNReal.ofReal_mul (sq_nonneg κ)]
  refine le_trans ?_ (mul_le_mul_right hS _)
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [h₀] with u hu
  rcases hu.eq_or_lt with rfl | hu
  · simp
  · rw [← ENNReal.ofReal_inv_of_pos hu, ← ENNReal.ofReal_mul (sq_nonneg κ)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg κ)
    rw [inv_mul_eq_div, le_div_iff₀ hu]
    nlinarith only [mul_pos hu hκ, sq_nonneg κ]

/-- A sequence whose distances are controlled by the increments of a convergent sequence of numbers is a Cauchy sequence. -/
theorem cauchySeq_of_sq_le {E : Type*} [NormedAddCommGroup E] {a : ℕ → E} {e : ℕ → ℝ} {L : ℝ} (he : Tendsto e atTop (𝓝 L)) (h : ∀ m n, m ≤ n → ‖a n - a m‖ ^ 2 ≤ |e n - e m|) : CauchySeq a := by
  refine Metric.cauchySeq_iff'.2 fun δ hδ => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 he.cauchySeq (δ ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le ((h N n hn).trans_lt (by simpa only [Real.dist_eq] using hN n hn))

end Phi44Eps.Proofs.SpectralCost
