module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite Young inequality

The scale kernel in `LiftSquareSum` at L4232–L4236 can be restricted to finite
sets of scales. The finite estimate follows by weighted Cauchy–Schwarz.
-/

public section

namespace SigmaModel.Tools

/-- The squared counting estimate for a nonnegative rectangular kernel. -/
theorem finite_kernel_square_le {I J : Type*} [Fintype I] [Fintype J]
    (K : I → J → ℝ) (f : J → ℝ) {r c : ℝ} (hr : 0 ≤ r)
    (hK : ∀ i j, 0 ≤ K i j) (hrow : ∀ i, (∑ j, K i j) ≤ r)
    (hcol : ∀ j, (∑ i, K i j) ≤ c) :
    (∑ i, (∑ j, K i j * f j) ^ 2) ≤ r * c * ∑ j, f j ^ 2 := by
  have hpoint (i : I) :
      (∑ j, K i j * f j) ^ 2 ≤ r * ∑ j, K i j * f j ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => Real.sqrt (K i j)) (fun j => Real.sqrt (K i j) * f j)
    have hmul (j : J) :
        Real.sqrt (K i j) * (Real.sqrt (K i j) * f j) = K i j * f j := by
      rw [← mul_assoc, Real.mul_self_sqrt (hK i j)]
    simp only [hmul, mul_pow, Real.sq_sqrt (hK i _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hrow i)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hK i j) (sq_nonneg _)))
  calc
    _ ≤ ∑ i, r * ∑ j, K i j * f j ^ 2 := Finset.sum_le_sum fun i _ => hpoint i
    _ = r * ∑ j, (∑ i, K i j) * f j ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ r * ∑ j, c * f j ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hr
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

private theorem sum_comp_le_tsum {T G : Type*} [Fintype T]
    (w : G → ℝ) (hw : ∀ z, 0 ≤ w z) (hs : Summable w)
    (e : T → G) (he : Function.Injective e) :
    (∑ t, w (e t)) ≤ ∑' z, w z := by
  calc
    _ = ∑' t, w (e t) := (tsum_fintype _).symm
    _ ≤ _ := (hasSum_fintype (fun t => w (e t))).summable.tsum_le_tsum_of_inj e he
      (fun z _ => hw z) (fun _ => le_rfl) hs

/-- Young's squared counting inequality on finite subsets of an additive group. -/
theorem finite_convolution_square_le {G I J : Type*} [AddGroup G]
    [Fintype I] [Fintype J] (x : I → G) (y : J → G)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (w : G → ℝ) (hw : ∀ z, 0 ≤ w z) (hs : Summable w) (f : J → ℝ) :
    (∑ i, (∑ j, w (x i - y j) * f j) ^ 2) ≤ (∑' z, w z) ^ 2 * ∑ j, f j ^ 2 := by
  rw [pow_two]
  refine finite_kernel_square_le (fun i j => w (x i - y j)) f
    (tsum_nonneg hw) (fun _ _ => hw _)
    (fun i => sum_comp_le_tsum w hw hs (fun j => x i - y j) ?_)
    (fun j => sum_comp_le_tsum w hw hs (fun i => x i - y j) ?_)
  · intro a b h
    exact hy (by simpa using h)
  · intro a b h
    exact hx (by simpa using h)

end SigmaModel.Tools
