module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The second moment of `K_R`

Paper `paper/phi44eps.tex`, line 2350: the second moment of `K_R` is `6R²`. Only the bound `C R²` for `R ≥ 1` is used. It follows from the exponential moments of the heat kernel, as in
`Proofs/S8/Cutoff/Moments.lean`, from which the two estimates of the weights are copied.
-/

public section

namespace Phi44Eps.Proofs.InsertionResponse

open Cutoff

private theorem expRate_single (i : Fin 3) (a : ℝ) : expRate (Pi.single i a) = 2 * (Real.cosh a - 1) := by
  rw [expRate, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, Real.cosh_zero, sub_self, mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

private theorem expWeight_single (i : Fin 3) (a : ℝ) (x : Site) : expWeight (Pi.single i a) x = Real.exp (a * x i) := by
  rw [expWeight, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul]) (fun h => absurd (Finset.mem_univ i) h),
    Pi.single_eq_same]

private theorem rate_le {R : ℝ} (hR : 1 ≤ R) (i : Fin 3) {a : ℝ} (ha : a ^ 2 = (R ^ 2)⁻¹) : R ^ 2 * expRate (Pi.single i a) ≤ 2 := by
  have hR0 : 0 < R ^ 2 := by positivity
  have h1 : a ^ 2 ≤ 1 := by
    rw [ha]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hR)
  have h2 : Real.cosh a - 1 ≤ a ^ 2 := by
    have h3 := (Real.cosh_le_exp_half_sq a).trans (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith : a ^ 2 / 2 < 1))
    have h4 : 0 < 1 - a ^ 2 / 2 := by linarith
    have h5 : 1 / (1 - a ^ 2 / 2) ≤ 1 + a ^ 2 := by
      rw [div_le_iff₀ h4]
      nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 h1)]
    linarith
  rw [expRate_single]
  have h3 := mul_le_mul_of_nonneg_left h2 hR0.le
  rw [ha, mul_inv_cancel₀ hR0.ne'] at h3
  linarith

/-- `|x|²` is at most `2R²` times the sum of the weights `e^{±x_i/R}`. -/
private theorem norm_sq_le {R : ℝ} (hR : 0 < R) (x : Site) :
    siteNorm x ^ 2 ≤ 2 * R ^ 2 * ∑ i, (expWeight (Pi.single i R⁻¹) x + expWeight (Pi.single i (-R⁻¹)) x) := by
  rw [siteNorm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [expWeight_single, expWeight_single]
  have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg (R⁻¹ * (x i : ℝ)))
  have h2 : Real.exp |R⁻¹ * (x i : ℝ)| ≤ Real.exp (R⁻¹ * x i) + Real.exp (-R⁻¹ * x i) := by
    rcases abs_cases (R⁻¹ * (x i : ℝ)) with h | h <;> rw [h.1]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [sq_abs] at h1
  have h3 : (R⁻¹ * (x i : ℝ)) ^ 2 / 2 ≤ Real.exp (R⁻¹ * x i) + Real.exp (-R⁻¹ * x i) := by
    have := abs_nonneg (R⁻¹ * (x i : ℝ))
    linarith
  calc (x i : ℝ) ^ 2 = 2 * R ^ 2 * ((R⁻¹ * (x i : ℝ)) ^ 2 / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **The second moment of `K_R`** is at most `C R²`, for `R ≥ 1`. -/
theorem heat_second_moment : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
    (Summable fun x => smoothingKernel R x * siteNorm x ^ 2) ∧ ∑' x, smoothingKernel R x * siteNorm x ^ 2 ≤ C * R ^ 2 := by
  refine ⟨12 * Real.exp 2, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have h1 (i : Fin 3) (a : ℝ) := hasSum_heatKernel_mul_expWeight (sq_nonneg R) (Pi.single i a)
  have h2 := (hasSum_sum fun (i : Fin 3) (_ : i ∈ Finset.univ) => (h1 i R⁻¹).add (h1 i (-R⁻¹))).mul_left (2 * R ^ 2)
  have h0 (x : Site) : 0 ≤ smoothingKernel R x := Kernels.heatKernel_nonneg (sq_nonneg R) x
  have hle (x : Site) : smoothingKernel R x * siteNorm x ^ 2 ≤
      2 * R ^ 2 * ∑ i : Fin 3, (heatKernel (R ^ 2) x * expWeight (Pi.single i R⁻¹) x + heatKernel (R ^ 2) x * expWeight (Pi.single i (-R⁻¹)) x) := by
    refine (mul_le_mul_of_nonneg_left (norm_sq_le hR0 x) (h0 x)).trans_eq ?_
    simp only [← mul_add, ← Finset.mul_sum, smoothingKernel]
    ring
  have hs := Summable.of_nonneg_of_le (fun x => mul_nonneg (h0 x) (sq_nonneg _)) hle h2.summable
  refine ⟨hs, (hs.tsum_le_tsum hle h2.summable).trans (h2.tsum_eq.trans_le ?_)⟩
  have h3 (i : Fin 3) : Real.exp (R ^ 2 * expRate (Pi.single i R⁻¹)) + Real.exp (R ^ 2 * expRate (Pi.single i (-R⁻¹))) ≤ Real.exp 2 + Real.exp 2 :=
    add_le_add (Real.exp_le_exp.2 (rate_le hR i (by rw [inv_pow]))) (Real.exp_le_exp.2 (rate_le hR i (by rw [neg_sq, inv_pow])))
  calc _ ≤ 2 * R ^ 2 * ∑ _i : Fin 3, (Real.exp 2 + Real.exp 2) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h3 i) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Phi44Eps.Proofs.InsertionResponse
