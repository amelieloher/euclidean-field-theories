module

public import Phi44.Proofs.Foundations.GPPS.Limit.FreeCovariance
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Polynomial approximation with a quadratic exponential error envelope -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

@[expose] public noncomputable def expTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, x ^ j / j.factorial

private theorem expTaylor_tendsto (x : ℝ) :
    Tendsto (fun n => expTaylor n x) atTop (𝓝 (Real.exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

/-- Doubling the argument of the absolute exponential provides a
geometric bound on the tail of its series. -/
public theorem expTaylor_error (n : ℕ) (x : ℝ) :
    |Real.exp x - expTaylor n x| ≤ (2⁻¹ : ℝ) ^ n * Real.exp (2 * |x|) := by
  have H := ((expTaylor_tendsto x).sub (tendsto_const_nhds (x := expTaylor n x))).abs
  apply le_of_tendsto H
  filter_upwards [eventually_ge_atTop n] with k hk
  let t (j : ℕ) := x ^ j / (j.factorial : ℝ)
  change |(∑ j ∈ Finset.range k, t j) - ∑ j ∈ Finset.range n, t j| ≤ _
  rw [← Finset.sum_Ico_eq_sub _ hk]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (j : ℕ) (hj : j ∈ Finset.Ico n k) :
      |t j| ≤ (2⁻¹ : ℝ) ^ n * ((2 * |x|) ^ j / j.factorial) := by
    have hpow : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_Ico.mp hj).1
    calc
      _ = (2⁻¹ : ℝ) ^ j * ((2 * |x|) ^ j / j.factorial) := by
        rw [abs_div, abs_pow, abs_of_nonneg (show 0 ≤ (j.factorial : ℝ) from Nat.cast_nonneg _), ← mul_div_assoc, ← mul_pow]
        norm_num [← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (show Finset.Ico n k ⊆ Finset.range k from ?_)
    (fun j _ _ => by positivity)).trans (Real.sum_le_exp_of_nonneg (by positivity) _)
  exact fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2

public theorem spinPolynomial_taylor {f : Field → ℝ} (hf : f ∈ spinPolynomials) (n : ℕ) :
    (fun φ => expTaylor n (f φ)) ∈ spinPolynomials := by
  have hmem (j : ℕ) : ((j.factorial : ℝ)⁻¹ • f ^ j) ∈ spinPolynomials :=
    Submodule.smul_mem _ _ (spinPolynomial_pow hf j)
  convert Submodule.sum_mem spinPolynomials (fun j (_ : j ∈ Finset.range n) => hmem j) using 1
  funext φ
  simp only [expTaylor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, div_eq_inv_mul]

end Phi44.Proofs.GPPSLimit
