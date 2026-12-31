module

public import SigmaModel.Defs.FormCalc.Box
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Norm estimates for the graph and for the trace comparison, L5123–L5134. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostTraceLow

/-- Young's inequality for the squared norm of a sum with a freely chosen loss. -/
theorem norm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (u v : E)
    {e : ℝ} (he : 0 < e) :
    ‖u + v‖ ^ 2 ≤ (1 + e) * ‖u‖ ^ 2 + (1 + e⁻¹) * ‖v‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (u + v)) (norm_add_le u v) 2
  have hy := sq_nonneg (e * ‖u‖ - ‖v‖)
  have hz : e * e⁻¹ = 1 := mul_inv_cancel₀ he.ne'
  have hx : 2 * ‖u‖ * ‖v‖ ≤ e * ‖u‖ ^ 2 + e⁻¹ * ‖v‖ ^ 2 := by
    apply (le_of_mul_le_mul_left ?_ he)
    calc
      _ ≤ (e * ‖u‖) ^ 2 + ‖v‖ ^ 2 := by nlinarith only [hy]
      _ = _ := by rw [mul_add, ← mul_assoc, ← mul_assoc, hz, one_mul]; ring
  nlinarith only [h, hx]

/-- Scaling a real random variable with a nonnegative constant. -/
theorem scaled_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} {f : Ω → ℝ} {a C : ℝ} (ha : 0 ≤ a)
    (h : eLpNorm f p μ ≤ ENNReal.ofReal C) :
    eLpNorm (fun x => a * f x) p μ ≤ ENNReal.ofReal (a * C) := by
  change eLpNorm (a • f) p μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal ha, ENNReal.ofReal_mul ha]
  gcongr

/-- A squared scalar norm lowers its moment order by two. -/
theorem square_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (hf : Measurable f)
    (h : eLpNorm f (ENNReal.ofReal (2 * m)) μ ≤ ENNReal.ofReal C) :
    eLpNorm (fun x => f x ^ 2) (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (C ^ 2) := by
  have he := eLpNorm_norm_rpow (μ := μ) (p := ENNReal.ofReal m) f hf.aestronglyMeasurable
    (show (0 : ℝ) < 2 by norm_num)
  rw [← ENNReal.ofReal_mul hm.le, mul_comm m 2] at he
  have he' : (fun x => ‖f x‖ ^ (2 : ℝ)) = (fun x => f x ^ 2) := by
    funext x
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [he'] at he
  rw [he, ENNReal.ofReal_pow hC]
  rw [ENNReal.rpow_two]
  exact pow_le_pow_left' h 2

/-- Minkowski for finite sums of real variables with explicit real bounds. -/
theorem finite_moment {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι) (f : ι → Ω → ℝ)
    (C : ι → ℝ) (hC : ∀ i ∈ s, 0 ≤ C i)
    (h : ∀ i ∈ s, eLpNorm (f i) p μ ≤ ENNReal.ofReal (C i)) :
    eLpNorm (fun x => ∑ i ∈ s, f i x) p μ ≤ ENNReal.ofReal (∑ i ∈ s, C i) := by
  simp_rw [← Finset.sum_apply]
  refine (eLpNorm_sum_le hp).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg hC]
  exact Finset.sum_le_sum h

end SigmaModel.CostTraceLow
