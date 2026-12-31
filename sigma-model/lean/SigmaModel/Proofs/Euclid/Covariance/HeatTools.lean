module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Finite coordinate and moment bounds for heat differentiation
Used in EuclidHeatGradient, P2:L2616.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace SigmaModel.EuclidCovariance

theorem linear_apply_sum {I : Type*} [Fintype I] [DecidableEq I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : (I → ℝ) →L[ℝ] E) (v : I → ℝ) :
    D v = ∑ i, v i • D (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
  apply sum_congr rfl
  intro i _
  rw [show Pi.single i (v i) = v i • (Pi.single i 1 : I → ℝ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]

theorem sup_norm_le_euclidean {I : Type*} [Fintype I] (v : I → ℝ) :
    ‖v‖ ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ I)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℝ I) i

theorem integrable_shifted_power {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : Ω → ℝ}
    (hm : ∀ k : ℕ, MemLp m (k : ℝ≥0∞) μ)
    (hm0 : ∀ x, 0 ≤ m x) (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    Integrable (fun x => (a + m x) ^ k) μ := by
  have h : MemLp (fun x => a + m x) (k : ℝ≥0∞) μ :=
    (memLp_const a).add (hm k)
  have hi := h.integrable_norm_pow'
  simpa only [Real.norm_eq_abs, abs_of_nonneg (add_nonneg ha (hm0 _))] using hi

end SigmaModel.EuclidCovariance
