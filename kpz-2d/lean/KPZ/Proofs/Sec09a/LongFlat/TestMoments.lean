module

import KPZ.Proofs.Common.Covariance
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp

/-!
# Weighted covariance estimate for long flat ranges

The harmonic weighting of the centred local tests in
Step 1 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory

namespace KPZ.LongFlat

/-- The sum of the tests with weights `1/j` gives the square-root harmonic factor
in Step 1 of the proof of Lemma 9.13. -/
theorem weightedLocalTestCovariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : MemLp F 2 P)
    {V : ℕ → Ω → ℝ} {S : Finset ℕ} {a B : ℝ}
    (hj : ∀ j ∈ S, 0 < j) (hV : ∀ j ∈ S, MemLp (V j) 2 P)
    (hcenter : ∀ j ∈ S, ∫ ω, V j ω ∂P = 0)
    (hindep : Set.Pairwise ↑S fun i j => IndepFun (V i) (V j) P)
    (hsecond : ∀ j ∈ S, variance (V j) P ≤ B * j)
    (hcov : ∀ j ∈ S, a ≤ ∫ ω, F ω * V j ω ∂P) :
    a * (∑ j ∈ S, (j : ℝ)⁻¹) ≤
      Real.sqrt (variance F P) * Real.sqrt (B * ∑ j ∈ S, (j : ℝ)⁻¹) := by
  let W : ℕ → Ω → ℝ := fun j ω => (j : ℝ)⁻¹ * V j ω
  let X : Ω → ℝ := ∑ j ∈ S, W j
  have hW (j : ℕ) (h : j ∈ S) : MemLp (W j) 2 P := (hV j h).const_mul _
  have hX : MemLp X 2 P := memLp_finsetSum' _ hW
  have hXmean : ∫ ω, X ω ∂P = 0 := by
    change (∫ ω, (∑ j ∈ S, W j) ω ∂P) = _
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun j hj => (hW j hj).integrable (by norm_num))]
    exact Finset.sum_eq_zero fun j hj => by simp [W, integral_const_mul, hcenter j hj]
  have hXvar : variance X P ≤ B * ∑ j ∈ S, (j : ℝ)⁻¹ := by
    rw [IndepFun.variance_sum hW, Finset.mul_sum]
    · refine Finset.sum_le_sum fun j h => ?_
      unfold W
      rw [variance_const_mul]
      have hpos : (0 : ℝ) < j := by exact_mod_cast hj j h
      calc
        ((j : ℝ)⁻¹) ^ 2 * variance (V j) P ≤ ((j : ℝ)⁻¹) ^ 2 * (B * j) :=
          mul_le_mul_of_nonneg_left (hsecond j h) (sq_nonneg _)
        _ = B * (j : ℝ)⁻¹ := by field_simp
    · intro i hi j hj hij
      exact (hindep hi hj hij).comp (measurable_const.mul measurable_id)
        (measurable_const.mul measurable_id)
  calc
    a * (∑ j ∈ S, (j : ℝ)⁻¹) ≤ ∫ ω, F ω * X ω ∂P := by
      change _ ≤ ∫ ω, F ω * (∑ j ∈ S, W j) ω ∂P
      simp only [Finset.sum_apply, Finset.mul_sum]
      have hprod (j : ℕ) (hj : j ∈ S) : Integrable (fun ω => F ω * W j ω) P :=
        hF.integrable_mul (hW j hj)
      rw [integral_finsetSum _ hprod]
      refine Finset.sum_le_sum fun j hj => ?_
      simp only [W, mul_left_comm (F _), integral_const_mul]
      simpa only [mul_comm a] using
        mul_le_mul_of_nonneg_left (hcov j hj) (inv_nonneg.mpr (Nat.cast_nonneg j))
    _ ≤ Real.sqrt (variance F P) * Real.sqrt (variance X P) :=
      KPZ.integral_mul_le_stdDev hF hX hXmean
    _ ≤ Real.sqrt (variance F P) * Real.sqrt (B * ∑ j ∈ S, (j : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXvar) (Real.sqrt_nonneg _)

end KPZ.LongFlat
