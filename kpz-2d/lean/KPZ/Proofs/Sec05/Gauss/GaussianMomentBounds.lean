module

public import KPZ.Proofs.Sec05.Gauss.FreeOscillator
import Mathlib.Analysis.MeanInequalities

/-!
Quantitative moment estimates for the logarithmic envelope times the
polynomial factors in the Gaussian oscillator form.
-/

open Filter MeasureTheory ProbabilityTheory

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A moment of the envelope controls its lower powers times polynomial weights. -/
public theorem gauss_envelope_polynomial (b : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Z : E → ℝ} {a k : ℕ} {C : ℝ},
      Measurable Z → (∀ x, 1 ≤ Z x) → 2 * a ≤ k →
      Integrable (fun x => Z x ^ k) (stdGaussian E) →
      (∫ x, Z x ^ k ∂stdGaussian E) ≤ C →
      Integrable (fun x => Z x ^ a * (1 + ‖x‖) ^ b) (stdGaussian E) ∧
        (∫ x, Z x ^ a * (1 + ‖x‖) ^ b ∂stdGaussian E) ≤ (C + B) / 2 := by
  let μ := stdGaussian E
  let Q (x : E) := (1 + ‖x‖) ^ (2 * b)
  have hQ (x : E) : 0 ≤ Q x := pow_nonneg (by positivity) _
  have hP : Continuous (fun x : E => (1 + ‖x‖) ^ (2 * b)) :=
    (continuous_const.add continuous_norm).pow _
  have hi : Integrable Q μ := gauss_integrable_of_growth hP.aestronglyMeasurable (2 * b)
    zero_le_one (fun x => by rw [Real.norm_of_nonneg (hQ x), one_mul])
  let B := ∫ x, Q x ∂μ
  refine ⟨B, integral_nonneg hQ, ?_⟩
  intro Z a k C hZ hZ₀ hk hZi hZb
  have hh (x : E) : Z x ^ a * (1 + ‖x‖) ^ b ≤ (Z x ^ k + Q x) / 2 := by
    have H := sq_nonneg (Z x ^ a - (1 + ‖x‖) ^ b)
    have H' := pow_le_pow_right₀ (hZ₀ x) hk
    rw [pow_mul'] at H'
    change (Z x ^ a) ^ 2 ≤ Z x ^ k at H'
    have hQ' : Q x = ((1 + ‖x‖) ^ b) ^ 2 := by simp only [Q, pow_mul']
    rw [hQ']
    nlinarith only [H, H']
  have hj : Integrable (fun x => (Z x ^ k + Q x) / 2) μ := (hZi.add hi).div_const _
  have hF : Measurable (fun x => Z x ^ a * (1 + ‖x‖) ^ b) :=
    (hZ.pow_const _).mul ((continuous_const.add continuous_norm).pow _).measurable
  have h₀ (x : E) : 0 ≤ Z x ^ a * (1 + ‖x‖) ^ b :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (hZ₀ x)) _) (by positivity)
  have hI := hj.mono' hF.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h₀ x)]
    exact hh x)
  refine ⟨hI, (integral_mono hI hj hh).trans ?_⟩
  rw [integral_div, integral_add hZi hi]
  exact div_le_div_of_nonneg_right (add_le_add_left hZb B) (by norm_num)

/-- A third moment and a three-halves moment control a mixed integral. -/
public theorem gauss_moment_product {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => f x ^ (3 : ℕ)) μ)
    (hj : Integrable (fun x => g x ^ (3 / 2 : ℝ)) μ) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) ≤ (∫ x, f x ^ (3 : ℕ) ∂μ) / 3 +
        (∫ x, g x ^ (3 / 2 : ℝ) ∂μ) / (3 / 2) := by
  have h (x : X) : f x * g x ≤ f x ^ (3 : ℕ) / 3 + g x ^ (3 / 2 : ℝ) / (3 / 2) := by
    have hp : (3 : ℝ).HolderConjugate (3 / 2) := by rw [Real.holderConjugate_iff]; norm_num
    have H := Real.young_inequality_of_nonneg (hf₀ x) (hg₀ x) hp
    rwa [show f x ^ (3 : ℝ) = f x ^ (3 : ℕ) from Real.rpow_natCast (f x) 3] at H
  have hψ : Integrable (fun x => f x ^ (3 : ℕ) / 3 + g x ^ (3 / 2 : ℝ) / (3 / 2)) μ :=
    (hi.div_const _).add (hj.div_const _)
  have hI := hψ.mono' (hf.mul hg).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hf₀ x) (hg₀ x))]
    exact h x)
  exact ⟨hI, (integral_mono hI hψ h).trans_eq (by
    rw [integral_add (hi.div_const _) (hj.div_const _), integral_div, integral_div])⟩

/-- The nonnegative (L^2) Cauchy–Schwarz inequality with the actual product integrable. -/
public theorem gauss_cauchy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => f x ^ 2) μ) (hj : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hF := (memLp_two_iff_integrable_sq hf).2 hi
  have hG := (memLp_two_iff_integrable_sq hg).2 hj
  have hp : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hp (ae_of_all _ hf₀) (ae_of_all _ hg₀)
    (by simpa only [ENNReal.ofReal_ofNat] using hF) (by simpa only [ENNReal.ofReal_ofNat] using hG)
  have H (x : X) : ‖f x * g x‖ ≤ (1 / 2 : ℝ) * (f x ^ 2 + g x ^ 2) := by
    rw [Real.norm_of_nonneg (mul_nonneg (hf₀ x) (hg₀ x))]
    nlinarith only [sq_nonneg (f x - g x)]
  refine ⟨((hi.add hj).const_mul (1 / 2)).mono' (hf.mul hg) (ae_of_all _ H), ?_⟩
  have he (r : ℝ) : r ^ (2 : ℝ) = r ^ (2 : ℕ) := Real.rpow_natCast r 2
  simpa only [he, Real.sqrt_eq_rpow] using hh

/-- A nonnegative measurable function dominated by an integrable function
is integrable and its integral is at most that of its majorant. -/
public theorem gauss_dominated_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  have hi := hg.mono' hf (ae_of_all _ fun x => (Real.norm_of_nonneg (hf₀ x)).trans_le (h x))
  exact ⟨hi, integral_mono hi hg h⟩

end KPZ
