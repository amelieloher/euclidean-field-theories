module

public import Phi44Eps.Proofs.S9.Transfer.Series
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Mathlib.Analysis.Complex.Exponential

/-!
# Exponential decay beats the weights
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-- An exponential decay on the lattice is faster than every power. -/
theorem exists_exp_le {c : ℝ} (hc : 0 < c) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site, Real.exp (-(c * siteNorm x)) ≤ C * (siteWeight x ^ k)⁻¹ := by
  refine ⟨k.factorial * (c⁻¹) ^ k * Real.exp c, by positivity, fun x => ?_⟩
  have hW := siteWeight_pos x
  have h1 := Real.pow_div_factorial_le_exp _ (mul_nonneg hc.le hW.le) k
  have h2 : Real.exp (c * siteWeight x) = Real.exp c * Real.exp (c * siteNorm x) := by rw [← Real.exp_add, siteWeight]; ring_nf
  rw [div_le_iff₀ (by positivity), h2, mul_pow] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  have h3 : siteWeight x ^ k = (c⁻¹) ^ k * (c ^ k * siteWeight x ^ k) := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  rw [h3]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  ring

theorem weight_le_prod {n : ℕ} (x : Fin n → Site) (i : Fin n) : siteWeight (x i) ≤ ∏ j, siteWeight (x j) := by
  rw [← mul_prod_erase univ (fun j => siteWeight (x j)) (mem_univ i)]
  exact le_mul_of_one_le_right (siteWeight_pos _).le (Finset.one_le_prod₀ fun j _ => one_le_weight _)

/-- The product of the weights bounds the diameter. -/
theorem diam_le_prod {n : ℕ} (x : Fin n → Site) : 1 + siteDiam x ≤ (∏ j, siteWeight (x j)) ^ 2 := by
  have hP := weight_le_prod x
  have h1 : 1 ≤ (∏ j, siteWeight (x j)) ^ 2 := one_le_pow₀ (Finset.one_le_prod₀ fun j _ => one_le_weight _)
  have h2 : siteDiam x ≤ (∏ j, siteWeight (x j)) ^ 2 - 1 := by
    refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have h3 : siteWeight (x i - x j) ≤ siteWeight (x i) * siteWeight (x j) := by
      have h4 := weight_add_le (x i) (-x j)
      have h5 : siteWeight (-x j) = siteWeight (x j) := by simpa [siteWeight] using weight_sub_comm 0 (x j)
      rwa [h5, ← sub_eq_add_neg] at h4
    have h6 : siteWeight (x i) * siteWeight (x j) ≤ (∏ j, siteWeight (x j)) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hP i) (hP j) (siteWeight_pos _).le ((siteWeight_pos _).le.trans (hP i))
    rw [dist_eq_norm, ← siteNorm_sub]
    have h7 : siteWeight (x i - x j) = 1 + siteNorm (x i - x j) := rfl
    linarith
  linarith

/-- A series of integrable functions with summable norms. -/
theorem integrable_tsum' {α ι : Type*} [Countable ι] [MeasurableSpace α] {μ : Measure α} {F : ι → α → ℝ} (h1 : ∀ i, Integrable (F i) μ) (h2 : Summable fun i => ∫ a, ‖F i a‖ ∂μ) (h3 : ∀ᵐ a ∂μ, Summable fun i => F i a) :
    Integrable (fun a => ∑' i, F i a) μ := by
  have hm : AEStronglyMeasurable (fun a => ∑' i, F i a) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun (s : Finset ι) a => ∑ i ∈ s, F i a) (fun s => (integrable_finsetSum s fun i _ => h1 i).1) (h3.mono fun a ha => ha.hasSum)
  refine ⟨hm, ?_⟩
  have h4 : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ = ∑' i, ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := by
    rw [lintegral_tsum fun i => (h1 i).1.enorm]
    exact tsum_congr fun i => (ofReal_integral_norm_eq_lintegral_enorm (h1 i)).symm
  refine lt_of_le_of_lt (lintegral_mono fun a => enorm_tsum_le_tsum_enorm) (h4.trans_lt ?_)
  exact lt_top_iff_ne_top.2 h2.tsum_ofReal_ne_top

end Phi44Eps.Proofs.Transfer
