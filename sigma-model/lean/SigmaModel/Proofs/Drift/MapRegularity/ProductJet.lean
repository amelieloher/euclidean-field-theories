module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-!
# Products of line derivatives for `DriftMapRegularity`

The Leibniz rule retains one variation per derivative in the
products of L2348. The estimate is independent of the index type.
-/

public section

namespace SigmaModel.DriftMapRegularity

open Finset

theorem iteratedDeriv_product_bound {ι : Type*} (s : Finset ι) {n : ℕ}
    (f : ι → ℝ → ℝ) (u : ℝ) (B r : ι → ℝ)
    (hB : ∀ i ∈ s, 0 ≤ B i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hSmooth : ∀ i ∈ s, ContDiffAt ℝ n (f i) u)
    (hBound : ∀ i ∈ s, ∀ j ≤ n, |iteratedDeriv j (f i) u| ≤ B i * (r i) ^ j) :
    ∀ j ≤ n, |iteratedDeriv j (fun v => ∏ i ∈ s, f i v) u| ≤
      (∏ i ∈ s, B i) * (∑ i ∈ s, r i) ^ j := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro j _
    cases j <;> simp [iteratedDeriv_const]
  | insert i s hi ih =>
    intro j hj
    have hm : ∀ k ∈ s, k ∈ insert i s := fun k hk => mem_insert_of_mem hk
    have h0 := ih (fun k hk => hB k (hm k hk)) (fun k hk => hr k (hm k hk))
      (fun k hk => hSmooth k (hm k hk)) (fun k hk => hBound k (hm k hk))
    have hi0 := mem_insert_self i s
    have hf : ContDiffAt ℝ j (f i) u := (hSmooth i hi0).of_le (by exact_mod_cast hj)
    have hg : ContDiffAt ℝ j (fun v => ∏ k ∈ s, f k v) u :=
      contDiffAt_prod fun k hk => (hSmooth k (hm k hk)).of_le (by exact_mod_cast hj)
    simp only [prod_insert hi, sum_insert hi]
    rw [iteratedDeriv_fun_mul hf hg]
    let M := ∏ k ∈ s, B k
    let R := ∑ k ∈ s, r k
    have hM : 0 ≤ M := prod_nonneg fun k hk => hB k (hm k hk)
    have hR : 0 ≤ R := sum_nonneg fun k hk => hr k (hm k hk)
    have hterm (k : ℕ) (hk : k ∈ range (j + 1)) :
        |(j.choose k : ℝ) * iteratedDeriv k (f i) u *
          iteratedDeriv (j - k) (fun v => ∏ l ∈ s, f l v) u| ≤
          (B i * M) * ((j.choose k : ℝ) * r i ^ k * R ^ (j - k)) := by
      have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have h₁ := hBound i hi0 k (hk'.trans hj)
      have h₂ := h0 (j - k) ((Nat.sub_le _ _).trans hj)
      have hpos : 0 ≤ (j.choose k : ℝ) * (B i * (r i) ^ k) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB i hi0) (pow_nonneg (hr i hi0) _))
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)) h₂
        (abs_nonneg _) hpos).trans_eq ?_
      ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
    rw [← mul_sum]
    have hadd : (∑ k ∈ range (j + 1), (j.choose k : ℝ) * r i ^ k * R ^ (j - k)) =
        (r i + R) ^ j := by
      rw [add_pow]
      apply sum_congr rfl
      intro k _
      ring
    rw [hadd]

end SigmaModel.DriftMapRegularity
