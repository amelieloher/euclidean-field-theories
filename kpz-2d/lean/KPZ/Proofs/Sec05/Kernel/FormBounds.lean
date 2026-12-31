module

public import KPZ.Proofs.Sec05.Kernel.LogNorm

/-!
# Bounds for the Gaussian form of the bridge ratio

The small-width bound is the potential bound of Step 3 of the proof of Proposition 5.6.
The spatial derivative acquires the factor of the bridge width. This also gives a
lower bound on the derivative of the logarithmic norm, uniform up to the endpoints
at fixed parameters.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff Topology

namespace KPZ.Kernel

public theorem norm_iteratedFDeriv_bridgeRatio_space {n : ℕ} {κ : ℝ → (Fin n → Plane) → ℝ}
    (T : ℝ) (Z X : Fin n → Plane) (s : ℝ) (y : Fin n → Plane) {k : ℕ}
    (hκ : ContDiff ℝ k (κ s)) :
    ‖iteratedFDeriv ℝ k (bridgeRatio κ T Z X s) y‖ =
      width T s ^ k * ‖iteratedFDeriv ℝ k (κ s) (bridgePoint T Z X s y)‖ := by
  let r := width T s
  let A := r • ContinuousLinearMap.id ℝ (Fin n → Plane)
  have he : iteratedFDeriv ℝ k (bridgeRatio κ T Z X s) y =
      r ^ k • iteratedFDeriv ℝ k (κ s) (bridgePoint T Z X s y) := by
    ext z
    change iteratedFDeriv ℝ k (fun y => κ s (centre T Z X s + A y)) y z =
      r ^ k • iteratedFDeriv ℝ k (κ s) (bridgePoint T Z X s y) z
    rw [iteratedFDeriv_affine hκ A]
    change iteratedFDeriv ℝ k (κ s) (bridgePoint T Z X s y) (fun j => r • z j) = _
    rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg (width_nonneg T s) _)]

private theorem integrable_gradientSq {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ 1 f) {B : ℝ} (hB : ∀ y, ‖fderiv ℝ f y‖ ≤ B) :
    Integrable (fun y => ∑ i, ‖particleGradient f y i‖ ^ 2) (stdGaussianConfig n) := by
  apply integrable_finsetSum
  intro i _
  have hGi : Continuous (fun y => particleGradient f y i) :=
    (continuous_apply i).comp (continuous_particleGradient hf)
  apply integrable_gaussian_of_bound (hGi.norm.pow 2) (B := B ^ 2)
  intro y
  change ‖‖particleGradient f y i‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_le_pi_norm (particleGradient f y) i).trans ((norm_particleGradient_le _ _).trans (hB y))) _

/-- A pointwise potential bound bounds the Gaussian logarithmic growth from above.
The derivative bound after the affine rescaling controls the negative part. -/
public theorem gaussianRate_bounds {n : ℕ} {f V : (Fin n → Plane) → ℝ} {r B₀ B₁ K : ℝ}
    (hr : 0 < r) (hf : ContDiff ℝ 1 f) (hV : Continuous V) (hK : 0 ≤ K)
    (hVb : ∀ y, 0 ≤ V y ∧ V y ≤ K) (h₀ : ∀ y, ‖f y‖ ≤ B₀)
    (h₁ : ∀ y, 1 ≤ f y) (hg : ∀ y, ‖fderiv ℝ f y‖ ≤ r * B₁) :
    let Q := (∫ y, (2 * r ^ 2 * V y * f y ^ 2 - ∑ i, ‖particleGradient f y i‖ ^ 2)
      ∂stdGaussianConfig n) / (2 * r ^ 2 * gaussianMass f)
    (-(n : ℝ) * B₁ ^ 2 / 2 ≤ Q ∧ Q ≤ K) := by
  dsimp only
  let μ := stdGaussianConfig n
  let : IsProbabilityMeasure μ := stdGaussianConfig_probability n
  let D (y : Fin n → Plane) := ∑ i, ‖particleGradient f y i‖ ^ 2
  let P (y : Fin n → Plane) := 2 * r ^ 2 * V y * f y ^ 2
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans (h₀ 0)
  have hfint : Integrable (fun y => f y ^ 2) μ := by
    apply integrable_gaussian_of_bound (hf.continuous.pow 2) (B := B₀ ^ 2)
    intro y
    change ‖f y ^ 2‖ ≤ _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h₀ y) _
  have hD : Integrable D μ := integrable_gradientSq hf hg
  have hP : Integrable P μ := by
    apply integrable_gaussian_of_bound ((continuous_const.mul hV).mul (hf.continuous.pow 2))
      (B := 2 * r ^ 2 * K * B₀ ^ 2)
    intro y
    change ‖2 * r ^ 2 * V y * f y ^ 2‖ ≤ _
    rw [norm_mul, norm_mul, norm_pow,
      Real.norm_of_nonneg (hVb y).1, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * r ^ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hVb y).2 (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) (h₀ y) 2) (sq_nonneg _) (by positivity)
  have hM := gaussianMass_one_le hf.continuous h₀ h₁
  have hM₀ : 0 < gaussianMass f := zero_lt_one.trans_le hM
  have hden : 0 < 2 * r ^ 2 * gaussianMass f := by positivity
  have hPot (y : Fin n → Plane) : P y ≤ (2 * r ^ 2 * K) * f y ^ 2 := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hVb y).2 (by positivity)) (sq_nonneg _)
  have hgrad (y : Fin n → Plane) : D y ≤ (n : ℝ) * (r * B₁) ^ 2 := by
    unfold D
    calc
      _ ≤ ∑ _i : Fin n, (r * B₁) ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _)
          ((norm_le_pi_norm (particleGradient f y) i).trans
            ((norm_particleGradient_le _ _).trans (hg y))) _
      _ = _ := by simp [nsmul_eq_mul]
  change -(n : ℝ) * B₁ ^ 2 / 2 ≤ (∫ y, (P y - D y) ∂μ) / _ ∧
    (∫ y, (P y - D y) ∂μ) / _ ≤ K
  constructor
  · apply (le_div_iff₀ hden).2
    have hpt (y : Fin n → Plane) : -((n : ℝ) * (r * B₁) ^ 2) ≤ P y - D y := by
      have hn : 0 ≤ P y :=
        mul_nonneg (mul_nonneg (by positivity) (hVb y).1) (sq_nonneg _)
      linarith only [hn, hgrad y]
    have hh := integral_mono (integrable_const _) (hP.sub hD) hpt
    have he : (∫ _y, -((n : ℝ) * (r * B₁) ^ 2) ∂μ) = -((n : ℝ) * (r * B₁) ^ 2) := by simp
    rw [he] at hh
    apply le_trans _ hh
    calc
      _ = -((n : ℝ) * (r * B₁) ^ 2) * gaussianMass f := by ring
      _ ≤ _ := by
        have hh' := mul_le_mul_of_nonpos_left hM (neg_nonpos.mpr (show 0 ≤ (n : ℝ) * (r * B₁) ^ 2 by positivity))
        simpa only [mul_one] using hh'
  · apply (div_le_iff₀ hden).2
    calc
      _ ≤ ∫ y, (2 * r ^ 2 * K) * f y ^ 2 ∂μ := by
        apply integral_mono (hP.sub hD) (hfint.const_mul _)
        intro y
        have hn : 0 ≤ D y := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact (sub_le_self _ hn).trans (hPot y)
      _ = _ := by
        rw [integral_const_mul]
        change (2 * r ^ 2 * K) * gaussianMass f = _
        ring

end KPZ.Kernel
