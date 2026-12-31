module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# t.xi.cov, helper: the variance of a conditional expectation ((e.condcov), second part, 05:244-247)

For a Markov kernel `κ` and a bounded Borel `f`, the variance under `ν` of `a ↦ ∫ f dκ(a)` is at most
`∫∫ f² dκ dν - (∫∫ f dκ dν)²`, the variance of `f` under the mixture: pointwise
`(∫ f dκ(a))² ≤ ∫ f² dκ(a)` (the variance under `κ(a)` is nonnegative).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.XiCov

open MeasureTheory ProbabilityTheory

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

/-- A bounded strongly measurable real function is in `L²` of a finite measure. -/
private theorem memLp_two_of_bound {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : StronglyMeasurable g) {B : ℝ} (hB : ∀ a, |g a| ≤ B) : MemLp g 2 μ :=
  MemLp.of_bound hg.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hB a)

/-- `|∫ f dμ| ≤ B` for a probability measure and `|f| ≤ B`. -/
private theorem abs_integral_le {μ : Measure β} [IsProbabilityMeasure μ] {f : β → ℝ} {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at h

/-- `(∫ f dμ)² ≤ ∫ f·f dμ` for a probability measure and a bounded Borel `f`. -/
private theorem sq_integral_le {μ : Measure β} [IsProbabilityMeasure μ] {f : β → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x * f x ∂μ := by
  have hL := memLp_two_of_bound (μ := μ) hf.stronglyMeasurable hB
  have h := variance_nonneg f μ
  rw [variance_eq_sub hL] at h
  have e : (fun x => f x * f x) = f ^ 2 := by funext x; simp [pow_two]
  rw [e]
  linarith

/-- **The variance of a mixture's conditional mean** is at most the variance under the mixture:
`Var_ν[a ↦ ∫ f dκ(a)] ≤ ∫∫ f·f dκ dν - (∫∫ f dκ dν)²`. -/
theorem variance_condMean_le (ν : Measure α) [IsProbabilityMeasure ν] (κ : Kernel α β)
    [IsMarkovKernel κ] {f : β → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    variance (fun a => ∫ x, f x ∂κ a) ν ≤
      ∫ a, ∫ x, f x * f x ∂κ a ∂ν - (∫ a, ∫ x, f x ∂κ a ∂ν) ^ 2 := by
  have hg : StronglyMeasurable fun a => ∫ x, f x ∂κ a := hf.stronglyMeasurable.integral_kernel
  have hg2 : StronglyMeasurable fun a => ∫ x, f x * f x ∂κ a :=
    (hf.mul hf).stronglyMeasurable.integral_kernel
  have hgB : ∀ a, |∫ x, f x ∂κ a| ≤ B := fun a => abs_integral_le hB
  have hfB : ∀ x, |f x * f x| ≤ B * B := fun x => by
    rw [abs_mul]; exact mul_le_mul (hB x) (hB x) (abs_nonneg _) ((abs_nonneg _).trans (hB x))
  have hg2B : ∀ a, |∫ x, f x * f x ∂κ a| ≤ B * B := fun a => abs_integral_le hfB
  rw [variance_eq_sub (memLp_two_of_bound hg hgB)]
  have hsq : ∀ a, ((fun a => ∫ x, f x ∂κ a) ^ 2) a ≤ ∫ x, f x * f x ∂κ a := fun a => by
    simpa using sq_integral_le (μ := κ a) hf hB
  have hI1 : Integrable ((fun a => ∫ x, f x ∂κ a) ^ 2) ν :=
    ((memLp_two_of_bound hg hgB).integrable_sq).congr (Filter.Eventually.of_forall fun a => by simp)
  have hI2 : Integrable (fun a => ∫ x, f x * f x ∂κ a) ν :=
    (memLp_two_of_bound hg2 hg2B).integrable one_le_two
  have hmono := integral_mono hI1 hI2 hsq
  linarith

end YMFlow.M2.Proofs.XiCov
