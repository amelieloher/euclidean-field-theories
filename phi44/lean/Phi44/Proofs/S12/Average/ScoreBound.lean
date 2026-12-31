module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith

/-!
# Dimension-free covariance bound for the observation score

The directional variance inequality in Step 3 (paper line 4254) controls
the full squared norm of the conditional gradient.
-/

open Filter MeasureTheory ProbabilityTheory

namespace Phi44.Proofs.Average

private theorem covariance_sq_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (covariance F G μ) ^ 2 ≤ variance F μ * variance G μ := by
  let f x := F x - ∫ z, F z ∂μ
  let g x := G x - ∫ z, G z ∂μ
  have hf : MemLp f 2 μ := hF.sub (memLp_const _)
  have hg : MemLp g 2 μ := hG.sub (memLp_const _)
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa only [ENNReal.ofReal_ofNat] using hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by simpa only [ENNReal.ofReal_ofNat] using hg
  have h := integral_mul_norm_le_Lp_mul_Lq hh hf' hg'
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  have hb : |covariance F G μ| ≤ Real.sqrt (variance F μ) * Real.sqrt (variance G μ) := by
    change |∫ x, f x * g x ∂μ| ≤ _
    rw [variance_eq_integral hF.aemeasurable, variance_eq_integral hG.aemeasurable]
    calc
      _ ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
      _ ≤ _ := by
        simp_rw [abs_mul]
        simpa only [Real.sqrt_eq_rpow] using h
  have hbs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)] at hbs

/-- Dualize the covariance bound in the direction of the covariance row. -/
public theorem covariance_row_sq_le {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (hF : MemLp F 2 μ) (B : Ω → V → ℝ) (hB : ∀ i, MemLp (fun x => B x i) 2 μ)
    (C : ℝ) (hC : 0 ≤ C)
    (hVar : ∀ e : V → ℝ, variance (fun x => ∑ i, e i * B x i) μ ≤ C * ∑ i, e i ^ 2) :
    ∑ i, covariance F (fun x => B x i) μ ^ 2 ≤ C * variance F μ := by
  let e (i : V) := covariance F (fun x => B x i) μ
  let U (x : Ω) := ∑ i, e i * B x i
  let q := ∑ i, e i ^ 2
  have hu : MemLp U 2 μ := memLp_finsetSum _ fun i _ => (hB i).const_mul (e i)
  have hcov : covariance F U μ = q := by
    rw [covariance_comm]
    unfold U
    rw [covariance_fun_sum_left (fun i => (hB i).const_mul (e i)) hF]
    simp only [covariance_const_mul_left]
    exact Finset.sum_congr rfl fun i _ => by rw [covariance_comm, ← show e i = covariance F (fun x => B x i) μ from rfl, pow_two]
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvarF := variance_nonneg F μ
  have hh := covariance_sq_bound hF hu
  rw [hcov] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (hVar e) hvarF)
  change q ≤ _
  rcases hq.eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg hC hvarF
  · apply (mul_le_mul_iff_right₀ hp).mp
    calc
      q * q = q ^ 2 := (pow_two q).symm
      _ ≤ variance F μ * (C * q) := hh'
      _ = _ := by ring

end Phi44.Proofs.Average
