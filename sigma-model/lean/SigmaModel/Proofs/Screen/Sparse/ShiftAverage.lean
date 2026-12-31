module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Averaging subproducts (L6134–L6141)

For factors at least one, a uniform lower bound on the frequency of each
factor permits a fixed integer power in every subproduct.
-/

public section

namespace SigmaModel.ScreenSparse

/-- If each factor occurs in at least two thirds of the families, the product
of their squares is bounded by the arithmetic mean of the cubed subproducts. -/
theorem product_le_shift_average {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    [Nonempty κ] [DecidableEq κ] (I : Finset ι) (G : ι → Finset κ) (f : ι → ℝ)
    (hf : ∀ i ∈ I, 1 ≤ f i)
    (hfreq : ∀ i ∈ I, 2 * Fintype.card κ ≤ 3 * (G i).card) :
    (∏ i ∈ I, f i ^ 2) ≤
      (∑ k : κ, ∏ i ∈ I.filter (fun i => k ∈ G i), f i ^ 3) / Fintype.card κ := by
  classical
  let N := Fintype.card κ
  let P (k : κ) := ∏ i ∈ I.filter (fun i => k ∈ G i), f i ^ 3
  have hN : 0 < N := Fintype.card_pos
  have hP (k : κ) : 0 ≤ P k := by
    exact Finset.prod_nonneg fun i hi => pow_nonneg (zero_le_one.trans (hf i
      (Finset.mem_filter.mp hi).1)) _
  have hprod : (∏ i ∈ I, f i ^ 2) ^ N ≤ ∏ k, P k := by
    rw [← Finset.prod_pow]
    simp only [P, Finset.prod_filter]
    rw [Finset.prod_comm]
    apply Finset.prod_le_prod₀
    · exact fun i hi => pow_nonneg (pow_nonneg (zero_le_one.trans (hf i hi)) _) _
    · intro i hi
      rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul, ← pow_mul]
      apply pow_le_pow_right₀ (hf i hi)
      simpa [N, Finset.filter_mem_eq_inter] using hfreq i hi
  have hg := Real.geom_mean_le_arith_mean (Finset.univ : Finset κ) (fun _ => 1) P
    (fun _ _ => zero_le_one) (by simpa [N] using (Nat.cast_pos.mpr hN : (0 : ℝ) < N))
    (fun k _ => hP k)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    one_mul] at hg
  have h0 : 0 ≤ ∏ i ∈ I, f i ^ 2 := Finset.prod_nonneg fun i hi =>
    pow_nonneg (zero_le_one.trans (hf i hi)) _
  have hroot := Real.rpow_le_rpow (pow_nonneg h0 N) hprod (by positivity : 0 ≤ (N : ℝ)⁻¹)
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'),
    Real.rpow_one] at hroot
  exact hroot.trans hg

end SigmaModel.ScreenSparse
