module

public import Phi44.Proofs.S7.Capacity.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# IMS estimate for overlapping cutoffs

Paper lines 1093–1097. Complete a family of bounded cutoffs to a family
with constant sum of squares. A uniform overlap bound controls the
difference of the auxiliary cutoff.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- Adding the auxiliary cutoff bounds the error using the given overlap
and Lipschitz estimates. The latter is expressed as a function of pairs
so that the same estimate can be used on torus edges and full kernels. -/
public theorem capacity_cutoff_ims {X I : Type*} [Fintype X] [Fintype I]
    (M : Matrix X X ℝ) (u : X → ℝ) (τ : I → X → ℝ) {C : ℝ}
    (hM : FormLE 0 M) (hτ : ∀ i x, 0 ≤ τ i x ∧ τ i x ≤ 1)
    (hcount : ∀ x, ((univ.filter fun i => τ i x ≠ 0).card : ℝ) ≤ C)
    (d : X → X → ℝ) (hd : ∀ x y, 0 ≤ d x y)
    (hlip : ∀ i x y, |τ i x - τ i y| ≤ d x y) :
    (∑ i, (fun x => τ i x * u x) ⬝ᵥ (M *ᵥ (fun x => τ i x * u x))) ≤
      (C + 1) * (u ⬝ᵥ (M *ᵥ u)) + (C + 2 * C ^ 2) *
        ∑ y, ∑ x, (|u x| * |M x y| * |u y|) * (d x y) ^ 2 := by
  classical
  let A (x : X) := univ.filter fun i => τ i x ≠ 0
  let S (x : X) := ∑ i, τ i x ^ 2
  have hS (x : X) : S x ≤ C := by
    calc
      _ = ∑ i ∈ A x, τ i x ^ 2 := by
        symm
        exact sum_filter_of_ne fun i _ hi => by
          exact fun h => hi (by simp [h])
      _ ≤ ∑ _i ∈ A x, (1 : ℝ) := sum_le_sum fun i _ => by
        simpa only [one_pow] using pow_le_pow_left₀ (hτ i x).1 (hτ i x).2 2
      _ ≤ _ := by simpa only [sum_const, nsmul_eq_mul, mul_one] using hcount x
  let aux (x : X) := Real.sqrt (C + 1 - S x)
  let t (i : Option I) : X → ℝ := i.elim aux τ
  have haux (x : X) : aux x ^ 2 = C + 1 - S x :=
    Real.sq_sqrt (by linarith only [hS x])
  have haux₁ (x : X) : 1 ≤ aux x := Real.one_le_sqrt.mpr (by linarith only [hS x])
  have ht (x : X) : ∑ i, t i x ^ 2 = C + 1 := by
    rw [Fintype.sum_option]
    change aux x ^ 2 + S x = _
    rw [haux, sub_add_cancel]
  have hdiff (x y : X) : (∑ i, (t i x - t i y) ^ 2) ≤ (2 * C + 4 * C ^ 2) * (d x y) ^ 2 := by
    let B := A x ∪ A y
    have hcard : (B.card : ℝ) ≤ 2 * C := by
      have hh : (B.card : ℝ) ≤ (((A x).card + (A y).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr (card_union_le (A x) (A y))
      rw [Nat.cast_add] at hh
      linarith only [hh, hcount x, hcount y]
    have hsup (f : I → ℝ) (hf : ∀ i, i ∉ B → f i = 0) : ∑ i, f i = ∑ i ∈ B, f i :=
      (sum_subset (subset_univ B) fun i _ hi => hf i hi).symm
    have hzero (i : I) (hi : i ∉ B) : τ i x = 0 ∧ τ i y = 0 := by
      simpa only [B, A, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] using hi
    have hsq : ∑ i, (τ i x - τ i y) ^ 2 ≤ 2 * C * (d x y) ^ 2 := by
      rw [hsup _ (fun i hi => by rw [(hzero i hi).1, (hzero i hi).2, sub_zero, zero_pow (by decide)])]
      calc
        _ ≤ ∑ _i ∈ B, (d x y) ^ 2 := sum_le_sum fun i _ => by
          rw [← sq_abs (τ i x - τ i y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hlip i x y) 2
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have hSdiff : |S x - S y| ≤ 4 * C * d x y := by
      unfold S
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [hsup _ (fun i hi => by simp only [(hzero i hi).1, (hzero i hi).2, sub_self, abs_zero])]
      calc
        _ ≤ ∑ _i ∈ B, 2 * d x y := sum_le_sum fun i _ => by
          rw [sq_sub_sq, mul_comm, abs_mul, abs_of_nonneg (add_nonneg (hτ i x).1 (hτ i y).1)]
          exact (mul_le_mul (hlip i x y) (show τ i x + τ i y ≤ 2 from by linarith only [(hτ i x).2, (hτ i y).2])
            (add_nonneg (hτ i x).1 (hτ i y).1) (hd x y)).trans_eq (mul_comm _ _)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num) (hd x y))).trans_eq (by ring)
    have hauxdiff : |aux x - aux y| ≤ 2 * C * d x y := by
      have h := mul_le_mul_of_nonneg_left (show 2 ≤ aux x + aux y from by linarith only [haux₁ x, haux₁ y])
        (abs_nonneg (aux x - aux y))
      rw [← abs_of_nonneg (show 0 ≤ aux x + aux y by linarith only [haux₁ x, haux₁ y]), ← abs_mul,
        mul_comm (aux x - aux y), ← sq_sub_sq, haux, haux, show C + 1 - S x - (C + 1 - S y) = S y - S x by ring] at h
      rw [abs_sub_comm (S y) (S x)] at h
      linarith only [h, hSdiff]
    rw [Fintype.sum_option]
    change (aux x - aux y) ^ 2 + ∑ i, (τ i x - τ i y) ^ 2 ≤ _
    have hauxdiff' : (aux x - aux y) ^ 2 ≤ (2 * C * d x y) ^ 2 := by
      rw [← sq_abs (aux x - aux y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hauxdiff 2
    nlinarith only [hauxdiff', hsq]
  have hZ := capacity_localization_le M u t hM ht
  change _ ≤ _ at hZ
  refine hZ.trans (add_le_add le_rfl ?_)
  simp only [mul_sum]
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro x _
  rw [← mul_sum, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdiff x y)
    (by positivity : 0 ≤ |u x| * |M x y| * |u y|)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  ring

end Phi44.Proofs
