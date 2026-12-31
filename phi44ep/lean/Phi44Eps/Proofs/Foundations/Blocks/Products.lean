module

public import Phi44Eps.Statements.Foundations.FndA.Blocks
import Phi44Eps.Proofs.Foundations.Blocks.WeakLimit
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Products of convergent laws, for functions with a Gaussian bound

Proof of `ProductLimitWithGaussianBound.Stmt`. The products converge weakly by `ProbabilityMeasure.continuous_pi`. The square of `F` is at most a multiple of
`∏ exp (2C φ(x)²)`, whose mean is a product of convergent factors, so it is bounded along the filter; then `tendsto_integral_of_sq_bound` applies.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs

theorem productLimitWithGaussianBound : Phi44Eps.ProductLimitWithGaussianBound.Stmt := by
  intro X _ ι l μ ν hμ hν hconv F hF ⟨C, hC⟩
  -- weak convergence of the factors and of the products
  let μ' : ι → X → ProbabilityMeasure ℝ := fun i x => ⟨μ i x, hμ i x⟩
  let ν' : X → ProbabilityMeasure ℝ := fun x => ⟨ν x, hν x⟩
  have hw1 : Tendsto μ' l (𝓝 ν') := by
    refine tendsto_pi_nhds.2 fun x => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    refine (hconv x f f.continuous ⟨‖f‖, fun s => ?_⟩).2.2
    exact (f.norm_coe_le_norm s).trans (le_mul_of_one_le_right (norm_nonneg f) (Real.one_le_exp (by positivity)))
  have hw : Tendsto (fun i => ProbabilityMeasure.pi (μ' i)) l (𝓝 (ProbabilityMeasure.pi ν')) :=
    (ProbabilityMeasure.continuous_pi.tendsto ν').comp hw1
  -- the Gaussian bound of the square
  let e : ℝ → ℝ := fun s => Real.exp (2 * C * s ^ 2)
  have he : ∀ x, Integrable e (ν x) ∧ (∀ᶠ i in l, Integrable e (μ i x)) ∧ Tendsto (fun i => ∫ s, e s ∂μ i x) l (𝓝 (∫ s, e s ∂ν x)) := by
    refine fun x => hconv x e (by fun_prop) ⟨max 1 (2 * C), fun s => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg s))).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  have hsq : ∀ φ : X → ℝ, F φ ^ 2 ≤ C ^ 2 * ∏ x, e (φ x) := by
    intro φ
    have h1 : C ^ 2 * ∏ x, e (φ x) = (C * Real.exp (C * ∑ x, φ x ^ 2)) ^ 2 := by
      rw [← Real.exp_sum, mul_pow, ← Real.exp_nat_mul, ← Finset.mul_sum]
      push_cast
      ring_nf
    rw [h1, ← sq_abs (F φ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC φ) 2
  have key : ∀ m : X → Measure ℝ, (∀ x, IsProbabilityMeasure (m x)) → (∀ x, Integrable e (m x)) →
      Integrable (fun φ => F φ ^ 2) (Measure.pi m) ∧ ∫ φ, F φ ^ 2 ∂Measure.pi m ≤ C ^ 2 * ∏ x, ∫ s, e s ∂m x := by
    intro m hm hi
    have hp : Integrable (fun φ : X → ℝ => C ^ 2 * ∏ x, e (φ x)) (Measure.pi m) := (Integrable.fintype_prod hi).const_mul _
    have hF2 : Integrable (fun φ => F φ ^ 2) (Measure.pi m) := by
      refine hp.mono' (hF.pow 2).measurable.aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq φ
    refine ⟨hF2, (integral_mono hF2 hp hsq).trans_eq ?_⟩
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun _ : X => e)]
  have hlim : Tendsto (fun i => C ^ 2 * ∏ x, ∫ s, e s ∂μ i x) l (𝓝 (C ^ 2 * ∏ x, ∫ s, e s ∂ν x)) :=
    (tendsto_finsetProd _ fun x _ => (he x).2.2).const_mul _
  have hbound : ∀ᶠ i in l, Integrable (fun φ => F φ ^ 2) (Measure.pi (μ i)) ∧ ∫ φ, F φ ^ 2 ∂Measure.pi (μ i) ≤ C ^ 2 * ∏ x, ∫ s, e s ∂ν x + 1 := by
    filter_upwards [eventually_all.2 fun x => (he x).2.1, hlim.eventually_le_const (lt_add_one _)] with i h1 h2
    exact ⟨(key (μ i) (hμ i) h1).1, (key (μ i) (hμ i) h1).2.trans h2⟩
  have hν2 := (key ν hν fun x => (he x).1).1
  refine ⟨Blocks.integrable_of_sq hF hν2, hbound.mono fun i hi => Blocks.integrable_of_sq hF hi.1, ?_⟩
  exact Blocks.tendsto_integral_of_sq_bound (μ := fun i => ProbabilityMeasure.pi (μ' i)) (ν := ProbabilityMeasure.pi ν') hw hF hbound hν2

end Phi44Eps.Proofs
