module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Moments.Covariance
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S17.Lower.Terms

/-!
# Conditional means for a mixture

Paper `paper/phi44eps.tex`, Proposition 18.1, lines 7616–7675. For a law `μ` and a Markov kernel `κ` let `P = κ ∘ₘ μ`. The mean of `F G` under `P` is close to that of the product of the conditional means if the
conditional variance of `F` is small (`abs_integral_mul_sub_le`), and the fourth moment of a conditional mean is at most that of the function (`mean_pow_four`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.BlockCostProof

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {κ : Kernel E F}

/-- The inequality of Cauchy and Schwarz with bounds of the two square means. -/
theorem abs_integral_mul_le_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {a b : ℝ} (ha : ∫ x, f x ^ 2 ∂P ≤ a) (hb : ∫ x, g x ^ 2 ∂P ≤ b) :
    |∫ x, f x * g x ∂P| ≤ √a * √b :=
  (TwoScale.abs_integral_mul_le hf hg).trans (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- A mean over a law, of a square: `(∫ f)² ≤ ∫ f²`. -/
theorem sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) : (∫ x, f x ∂P) ^ 2 ≤ ∫ x, f x ^ 2 ∂P := by
  have h1 := variance_nonneg f P
  rw [variance_eq_sub hf] at h1
  exact sub_nonneg.1 h1

/-- The square mean of a conditional mean is at most that of the function. -/
theorem mean_sq_le [IsMarkovKernel κ] [IsProbabilityMeasure μ] {f : F → ℝ} (hf : MemLp f 2 (κ ∘ₘ μ)) : ∫ k, (∫ y, f y ∂κ k) ^ 2 ∂μ ≤ ∫ y, f y ^ 2 ∂(κ ∘ₘ μ) := by
  rw [← ObsVariance.integral_mean hf.integrable_sq]
  refine integral_mono_ae (ObsVariance.memLp_mean hf).integrable_sq (ObsVariance.integrable_mean hf.integrable_sq) ?_
  filter_upwards [ObsVariance.ae_memLp hf] with k hk using sq_integral_le hk

/-- **The mean of a product and the conditional means** (line 7641). -/
theorem abs_integral_mul_sub_le [IsMarkovKernel κ] [IsProbabilityMeasure μ] {f g : F → ℝ} (hf : MemLp f 2 (κ ∘ₘ μ)) (hg : MemLp g 2 (κ ∘ₘ μ)) :
    |∫ y, f y * g y ∂(κ ∘ₘ μ) - ∫ k, (∫ y, f y ∂κ k) * ∫ y, g y ∂κ k ∂μ| ≤ √(∫ y, f y ^ 2 ∂(κ ∘ₘ μ) - ∫ k, (∫ y, f y ∂κ k) ^ 2 ∂μ) * √(∫ y, g y ^ 2 ∂(κ ∘ₘ μ)) := by
  have hm := ObsVariance.memLp_mean hf
  have hm' := ObsVariance.memLp_mean hg
  have h1 : Integrable (fun y => f y * g y) (κ ∘ₘ μ) := hf.integrable_mul hg
  have h2 : Integrable (fun k => (∫ y, f y ∂κ k) * ∫ y, g y ∂κ k) μ := hm.integrable_mul hm'
  have i1 := ObsVariance.integrable_mean hf.integrable_sq
  have i2 := ObsVariance.integrable_mean hg.integrable_sq
  have e1 : ∫ y, f y ^ 2 ∂(κ ∘ₘ μ) - ∫ k, (∫ y, f y ∂κ k) ^ 2 ∂μ = ∫ k, (∫ y, f y ^ 2 ∂κ k - (∫ y, f y ∂κ k) ^ 2) ∂μ := by
    rw [integral_sub i1 hm.integrable_sq, ObsVariance.integral_mean hf.integrable_sq]
  rw [e1, ← ObsVariance.integral_mean hg.integrable_sq, ← ObsVariance.integral_mean h1, ← integral_sub (ObsVariance.integrable_mean h1) h2]
  have hk0 : ∀ᵐ k ∂μ, 0 ≤ ∫ y, f y ^ 2 ∂κ k - (∫ y, f y ∂κ k) ^ 2 := by
    filter_upwards [ObsVariance.ae_memLp hf] with k hk using sub_nonneg.2 (sq_integral_le hk)
  refine Lower.abs_integral_le_sqrt hk0 (.of_forall fun k => integral_nonneg fun y => sq_nonneg _) (i1.sub hm.integrable_sq) i2 ?_
  filter_upwards [ObsVariance.ae_memLp hf, ObsVariance.ae_memLp hg, hk0] with k a1 a2 a3
  have a4 := ObsVariance.sq_covariance_le a1 a2
  rw [covariance_eq_sub a1 a2, variance_eq_sub a1] at a4
  have a5 : Var[g; κ k] ≤ ∫ y, g y ^ 2 ∂κ k := variance_le_expectation_sq a2.aestronglyMeasurable
  rw [← Real.sqrt_mul a3]
  exact Real.abs_le_sqrt (a4.trans (mul_le_mul_of_nonneg_left a5 a3))

/-- The fourth moment of a conditional mean is at most that of the function. -/
theorem mean_pow_four [IsMarkovKernel κ] [IsProbabilityMeasure μ] {f : F → ℝ} (hf : MemLp f 2 (κ ∘ₘ μ)) (h4 : Integrable (fun y => f y ^ 4) (κ ∘ₘ μ)) :
    Integrable (fun k => (∫ y, f y ∂κ k) ^ 4) μ ∧ ∫ k, (∫ y, f y ∂κ k) ^ 4 ∂μ ≤ ∫ y, f y ^ 4 ∂(κ ∘ₘ μ) := by
  have h5 : MemLp (fun y => f y ^ 2) 2 (κ ∘ₘ μ) := (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).2 (h4.congr (.of_forall fun y => show f y ^ 4 = (f y ^ 2) ^ 2 by ring))
  have hle : ∀ᵐ k ∂μ, (∫ y, f y ∂κ k) ^ 4 ≤ ∫ y, f y ^ 4 ∂κ k := by
    filter_upwards [ObsVariance.ae_memLp hf, ObsVariance.ae_memLp h5] with k a1 a2
    calc (∫ y, f y ∂κ k) ^ 4 = ((∫ y, f y ∂κ k) ^ 2) ^ 2 := by ring
      _ ≤ (∫ y, f y ^ 2 ∂κ k) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (sq_integral_le a1) 2
      _ ≤ ∫ y, (f y ^ 2) ^ 2 ∂κ k := sq_integral_le a2
      _ = _ := integral_congr_ae (.of_forall fun y => by ring)
  have i1 : Integrable (fun k => (∫ y, f y ∂κ k) ^ 4) μ := (ObsVariance.integrable_mean h4).mono' ((ObsVariance.memLp_mean hf).aestronglyMeasurable.pow 4) (hle.mono fun k hk => by
    rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  exact ⟨i1, (integral_mono_ae i1 (ObsVariance.integrable_mean h4) hle).trans_eq (ObsVariance.integral_mean h4)⟩

end Phi44Eps.Proofs.BlockCostProof
