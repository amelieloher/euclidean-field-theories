module

public import Phi44.Defs.S8b.Waves
public import Mathlib.Probability.Moments.SubGaussian
import Phi44.Proofs.S1314.Source.GaussianShift
import Phi44.Proofs.S1314.Source.GradientMoment
import Phi44.Proofs.S12.Metric.TunedMoments

/-! The gradient estimate of line 4617 from the (S3) moments and Gaussian
domination, for coupled level fields and shifts. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs.Source

private theorem abs_add_pow_eight_le (x y : ℝ) :
    (|x| + |y|) ^ 8 ≤ 256 * (|x| ^ 8 + |y| ^ 8) := by
  rcases le_total |x| |y| with h | h
  · have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg x) (abs_nonneg y)) (add_le_add h (le_refl |y|)) 8
    rw [← two_mul, mul_pow] at hh
    exact hh.trans (by nlinarith only [pow_nonneg (abs_nonneg x) (8 : ℕ)])
  · have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg x) (abs_nonneg y)) (add_le_add (le_refl |x|) h) 8
    rw [← two_mul, mul_pow] at hh
    exact hh.trans (by nlinarith only [pow_nonneg (abs_nonneg y) (8 : ℕ)])

/-- The translated gradient bound with moment assumptions supplied by
(S3) and subgaussian domination of the displacement. -/
public theorem observed_gradient_change
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g C : ℝ}
    (hC : 0 < C) (hS : SubGaussianMoments b Q M C mass g M)
    (j : ℕ) (hj : j ≤ M) [IsProbabilityMeasure (levelLaw b Q M mass g j)]
    {σ r : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hr : 0 < r)
    (A : ℝ) (hA : 0 ≤ A) (H : TorusField (levelSide Q b M j) → ℂ)
    (hH : ContDiff ℝ 3 H) (ho : ∀ ψ, H (-ψ) = -H ψ)
    (hThird : ∀ ψ xs, ‖derivEntryC 3 H ψ xs‖ ≤ A * envGrowth r 1 xs ψ)
    (φ δ : Ω → TorusField (levelSide Q b M j))
    (hφ : MeasurePreserving φ μ (levelLaw b Q M mass g j)) (hδ : Measurable δ)
    (hδG : ∀ y, HasSubgaussianMGF (fun ω => δ ω y) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (x : TorusSite (levelSide Q b M j)) :
    let F ω := ‖partialAt H x (φ ω + δ ω) - partialAt H x (φ ω)‖ ^ 2
    let B := 80640 * Real.exp (1 / 2) +
      256 * ((C * Real.sqrt 8) ^ 8 + 80640 * Real.exp (1 / 2)) +
      2 * Real.exp (8 ^ 2 * C ^ 2 * Real.exp 1) + 2 * Real.exp 32
    Integrable F μ ∧ ∫ ω, F ω ∂μ ≤
      (A * σ) ^ 2 * B * ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 8 := by
  intro F B
  let K := 80640 * Real.exp (1 / 2)
  have hK : 0 ≤ K := by positivity
  have hδInt (y : TorusSite (levelSide Q b M j)) :
      Integrable (fun ω => |δ ω y| ^ 8) μ ∧ ∫ ω, |δ ω y| ^ 8 ∂μ ≤ K * σ ^ 8 := by
    have hh := (hδG y).memLp 8
    refine ⟨?_, subGaussian_eighth_moment (hδG y) hσ le_rfl⟩
    simpa only [Real.norm_eq_abs, ENNReal.coe_ofNat, ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hh.integrable_norm_rpow (by norm_num) (by simp)
  have hφInt (y : TorusSite (levelSide Q b M j)) :
      Integrable (fun ω => |φ ω y| ^ 8) μ ∧ ∫ ω, |φ ω y| ^ 8 ∂μ ≤ (C * Real.sqrt 8) ^ 8 := by
    let f (z : TorusField (levelSide Q b M j)) := |z y| ^ 8
    have hf : Measurable f := by unfold f; fun_prop
    have h := (hS 8 (by norm_num)).1 j hj y
    have hL : (∫⁻ ψ, ENNReal.ofReal (f ψ) ∂levelLaw b Q M mass g j) ≤ ENNReal.ofReal ((C * Real.sqrt 8) ^ 8) := by
      have hh := ENNReal.rpow_le_rpow h (by norm_num : 0 ≤ (8 : ℝ))
      rw [← ENNReal.rpow_mul, show 1 / (8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (by positivity)] at hh
      simpa only [f, ← Real.norm_eq_abs, ENNReal.rpow_ofNat, ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _)] using hh
    have hf₀ (ψ : TorusField (levelSide Q b M j)) : 0 ≤ f ψ := by unfold f; positivity
    have hInt : Integrable f (levelLaw b Q M mass g j) := by
      refine ⟨hf.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf₀)]
      exact hL.trans_lt ENNReal.ofReal_lt_top
    have hmap : Integrable f (μ.map φ) := hφ.map_eq.symm ▸ hInt
    refine ⟨hmap.comp_measurable hφ.measurable, ?_⟩
    change (∫ ω, f (φ ω) ∂μ) ≤ _
    rw [← integral_map hφ.measurable.aemeasurable hmap.aestronglyMeasurable, hφ.map_eq,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf₀) hf.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hL).trans_eq (ENNReal.toReal_ofReal (by positivity))
  let T := 256 * ((C * Real.sqrt 8) ^ 8 + K)
  let E := 2 * Real.exp (8 ^ 2 * C ^ 2 * Real.exp 1)
  have hT : 0 ≤ T := by positivity
  have hE : 0 ≤ E := by positivity
  have hB : B = K + T + E + 2 * Real.exp 32 := rfl
  have hB₁ : K ≤ B := by rw [hB]; linarith only [hT, hE, Real.exp_pos 32]
  have hB₂ : T ≤ B := by rw [hB]; linarith only [hK, hE, Real.exp_pos 32]
  have hB₃ : E ≤ B := by rw [hB]; linarith only [hK, hT, Real.exp_pos 32]
  have hB₄ : Real.exp 32 + Real.exp 32 ≤ B := by rw [hB]; linarith only [hK, hT, hE]
  apply gradient_difference_second_moment hH ho hA hr hσ (hK.trans hB₁) hThird φ δ hφ.measurable hδ
  · intro y
    obtain ⟨hI, hM⟩ := hδInt y
    have he (ω : Ω) : (|δ ω y| / σ) ^ 8 = |δ ω y| ^ 8 / σ ^ 8 := by rw [div_pow]
    simp_rw [he]
    refine ⟨hI.div_const _, ?_⟩
    rw [integral_div]
    exact ((div_le_iff₀ (pow_pos hσ 8)).2 hM).trans hB₁
  · intro y
    obtain ⟨hI, hM⟩ := hδInt y
    obtain ⟨hI', hM'⟩ := hφInt y
    have hm : AEStronglyMeasurable (fun ω => (|φ ω y| + |δ ω y|) ^ 8) μ :=
      (show Measurable (fun ω => (|φ ω y| + |δ ω y|) ^ 8) from by
        have := hφ.measurable
        fun_prop).aestronglyMeasurable
    have hl := ((hI'.add hI).const_mul 256).mono' hm (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)]
      exact abs_add_pow_eight_le (φ ω y) (δ ω y))
    refine ⟨hl, (integral_mono hl ((hI'.add hI).const_mul 256) (fun ω => abs_add_pow_eight_le _ _)).trans ?_⟩
    rw [integral_const_mul]
    simp only [Pi.add_apply, integral_add hI' hI]
    have hd := hM.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ hσ.le hσ₁) hK).trans_eq (mul_one K))
    exact (mul_le_mul_of_nonneg_left (add_le_add hM' hd) (by norm_num)).trans hB₂
  · intro u
    obtain ⟨⟨he, hE⟩, _⟩ := metric_level_exponential_moments hC hS j hj u 8
    simp_rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    have hmap : Integrable (fun ψ : TorusField (levelSide Q b M j) => Real.exp (8 * |ψ u|))
        (μ.map φ) := hφ.map_eq.symm ▸ he
    refine ⟨hmap.comp_measurable hφ.measurable, ?_⟩
    change (∫ ω, (fun ψ : TorusField (levelSide Q b M j) => Real.exp (8 * |ψ u|)) (φ ω) ∂μ) ≤ _
    rw [← integral_map hφ.measurable.aemeasurable hmap.aestronglyMeasurable, hφ.map_eq]
    exact hE.trans hB₃
  · intro u
    have he := subGaussian_integrable_exp_abs (hδG u) 8
    simp_rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    refine ⟨he, ?_⟩
    have hPlus := (hδG u).integrable_exp_mul 8
    have hMinus := (hδG u).integrable_exp_mul (-8)
    have hpm := integral_mono he (hPlus.add hMinus) fun ω => by
      rcases le_total 0 (δ ω u) with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    simp only [Pi.add_apply, integral_add hPlus hMinus] at hpm
    have ht (t : ℝ) (ht : t ^ 2 = 64) : mgf (fun ω => δ ω u) μ t ≤ Real.exp 32 := by
      refine ((hδG u).mgf_le t).trans (Real.exp_le_exp.mpr ?_)
      change σ ^ 2 * t ^ 2 / 2 ≤ 32
      rw [ht]
      have h := pow_le_one₀ hσ.le hσ₁ (n := 2)
      linarith only [h]
    have hh := hpm.trans (add_le_add (ht 8 (by norm_num)) (ht (-8) (by norm_num)))
    exact hh.trans hB₄

end Phi44.Proofs.Source
