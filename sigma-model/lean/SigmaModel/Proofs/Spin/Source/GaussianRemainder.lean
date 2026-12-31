module

public import SigmaModel.Proofs.Spin.Source.GaussianRadiusTail
public import SigmaModel.Proofs.Spin.Source.GaussianNormMoments

/-!
# Integrated remainder on the free auxiliary chart
L3472–L3487. Local Taylor estimates with polynomial logarithmic losses
extend to the free Gaussian expectation by the radius tail. The
estimate applies also to products with polynomial insertions.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory SpinContraction
open scoped ENNReal

/-- Integrating a local remainder costs its stated power of the noise
and a polynomial factor in the chart scale. -/
theorem gaussian_integrated_remainder (K : ℝ) (hK : 1 ≤ K) (m h p : ℕ) (hm : 0 < m) :
    ∃ (b₀ : ℝ), 1 < b₀ ∧ ∀ b σ : ℝ, b₀ ≤ b →
      1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      ∀ {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (u : I → ℝ),
        P.PosSemidef → (∀ i, P i i ≤ K) → (∀ i, |u i| ≤ K * σ ^ 12) →
        (Fintype.card I : ℝ) ≤ K * σ ^ 20 →
        ∀ f : (I → ℝ) → ℝ, AEStronglyMeasurable f (gaussianCoords u P) →
        (∀ z, 0 ≤ f z) → (∀ z, f z ≤ K * σ ^ h * (1 + ‖z‖) ^ m) →
        (∀ z, ‖z‖ ≤ σ ^ 16 → f z ≤ K * spinNoise b ^ p * σ ^ h) →
        Integrable f (gaussianCoords u P) ∧
          (∫ z, f z ∂gaussianCoords u P) ≤ (K + 1) * spinNoise b ^ p * σ ^ h := by
  obtain ⟨C, hC, Hmom⟩ := gaussian_growth_second_moment m hm K
    (zero_le_one.trans hK)
  let d := 2 * h + 20 + 12 * (2 * m)
  let B := C * K ^ 2 * (1 + K) * K ^ (2 * m)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨bt, hbt, Htail⟩ := gaussian_radius_tail K (zero_lt_one.trans_le hK) (2 * p + 2)
  obtain ⟨bs, hbs, Hsmall⟩ := noise_mul_log_pow_small d (ε := B⁻¹) (inv_pos.mpr hB)
  refine ⟨max bt bs, hbt.trans_le (le_max_left _ _), ?_⟩
  intro b σ hb hσ hσ' I _ _ P u hP hdiag hu hcard f hf hfn hfg hlocal
  let μ := gaussianCoords u P
  let bad : Set (I → ℝ) := {z | σ ^ 16 < ‖z‖}
  have hbpos : 0 < b := (zero_lt_one.trans hbt).trans_le ((le_max_left _ _).trans hb)
  have hσ₁ : 1 ≤ σ := by
    linarith [Real.log_nonneg ((hbt.trans_le ((le_max_left _ _).trans hb)).le)]
  have hσ₀ : 0 ≤ σ := zero_le_one.trans hσ₁
  have hg : 0 < spinNoise b := by unfold spinNoise; positivity
  have hg₁ : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by
      nlinarith only [hbt.trans_le ((le_max_left _ _).trans hb)]))
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const continuous_norm.measurable
  obtain ⟨hLp, hmoment⟩ := Hmom P u hP hdiag (K * σ ^ 12) (K * σ ^ h)
    (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hσ₁)) (by positivity) hu f hf hfn hfg
  have hmom : (∫ z, f z ^ 2 ∂μ) ≤ B * σ ^ d := by
    refine hmoment.trans ?_
    have hc : 1 + (Fintype.card I : ℝ) ≤ (1 + K) * σ ^ 20 := by
      have hp := one_le_pow₀ hσ₁ (n := 20)
      nlinarith only [hp, hcard]
    calc
      _ ≤ C * (K * σ ^ h) ^ 2 * ((1 + K) * σ ^ 20) * (K * σ ^ 12) ^ (2 * m) := by
        gcongr
      _ = _ := by
        dsimp only [B, d]
        simp only [mul_pow, ← pow_mul, pow_add]
        ring
  have htail : (μ bad).toReal ≤ spinNoise b ^ (2 * p + 2) :=
    Htail b σ ((le_max_left _ _).trans hb) hσ P u hP hdiag hu hcard
  have hsmall : B * (spinNoise b * σ ^ d) ≤ 1 := by
    have h := Hsmall b σ ((le_max_right _ _).trans hb) hσ₀ hσ'
    exact (le_inv_mul_iff₀ hB).mp (by simpa only [mul_one] using h)
  have hprod : (∫ z, f z ^ 2 ∂μ) * (μ bad).toReal ≤ spinNoise b ^ (2 * p) := by
    refine (mul_le_mul hmom htail ENNReal.toReal_nonneg (by positivity)).trans ?_
    change B * σ ^ d * spinNoise b ^ (2 * p + 2) ≤ _
    rw [pow_add (spinNoise b) (2 * p) 2, pow_two]
    calc
      _ = (B * (spinNoise b * σ ^ d)) * (spinNoise b ^ (2 * p) * spinNoise b) := by ring
      _ ≤ 1 * (spinNoise b ^ (2 * p) * spinNoise b) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_of_le_one_right (pow_nonneg hg.le _) hg₁
  have htailInt := integral_on_small_event μ f hLp hfn bad hbad
  rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at htailInt
  have hti := htailInt.trans (Real.sqrt_le_sqrt hprod)
  rw [Nat.mul_comm 2 p, pow_mul, Real.sqrt_sq (pow_nonneg hg.le _)] at hti
  have hi := hLp.integrable (by norm_num)
  refine ⟨hi, ?_⟩
  rw [← integral_add_compl hbad hi]
  have hgood : (∫ z in badᶜ, f z ∂μ) ≤ K * spinNoise b ^ p * σ ^ h := by
    calc
      _ ≤ ∫ _ in badᶜ, K * spinNoise b ^ p * σ ^ h ∂μ :=
        setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn hbad.compl
          (fun z hz => hlocal z (le_of_not_gt hz))
      _ ≤ _ := by
        rw [setIntegral_const, smul_eq_mul]
        have hμ : μ Set.univ ≠ ⊤ := by simp
        have hle := ENNReal.toReal_mono hμ (measure_mono (Set.subset_univ badᶜ))
        exact mul_le_of_le_one_left (by positivity)
          (by simpa only [Measure.real, measure_univ, ENNReal.toReal_one] using hle)
  have hpow : spinNoise b ^ p ≤ spinNoise b ^ p * σ ^ h :=
    le_mul_of_one_le_right (pow_nonneg hg.le p) (one_le_pow₀ hσ₁)
  nlinarith only [hti, hgood, hpow]

end SigmaModel.SpinSource
