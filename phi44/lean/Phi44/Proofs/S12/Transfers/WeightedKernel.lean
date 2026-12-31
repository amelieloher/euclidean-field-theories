module

public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Proofs.S12.Transfers.Gram
public import Phi44.Proofs.S7.Coercive.Geometry

/-!
# The cost of conjugating one link

The log-Lipschitz weight yields a small exponentially decaying difference
kernel, to which Schur's test applies in Proposition 12.3, paper line 4078.
-/

open Matrix MeasureTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs.Transfers

private theorem abs_exp_sub_one_le_exp (t : ℝ) :
    |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht))]
    have h : 1 - Real.exp (-t) ≤ t := by linarith only [Real.add_one_le_exp (-t)]
    have hh := mul_le_mul_of_nonneg_right h (Real.exp_nonneg t)
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
    exact hh
  · rw [abs_of_nonpos ht, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht))]
    have h : -(Real.exp t - 1) ≤ -t := by linarith only [Real.add_one_le_exp t]
    exact h.trans (le_mul_of_one_le_right (neg_nonneg.mpr ht) (Real.one_le_exp (neg_nonneg.mpr ht)))

/-- The factor from a log weight difference times the original exponential
decay is bounded by the scale ratio times a weaker exponential. -/
public theorem weight_kernel_difference {r C s d t : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 0 ≤ d) (ht : |t| ≤ (r / 2) * s * d) {j : ℝ}
    (hj : |j| ≤ C * Real.exp (-r * d)) :
    |Real.exp t * j - j| ≤ (2 * C) * s * Real.exp (-(r / 4) * d) := by
  have ht' : |t| ≤ r / 2 * d :=
    ht.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hs') hd)
  have he : |Real.exp t - 1| ≤ ((r / 2) * s * d) * Real.exp (r / 2 * d) :=
    (abs_exp_sub_one_le_exp t).trans
      (mul_le_mul ht (Real.exp_le_exp.mpr ht') (Real.exp_nonneg _) (by positivity))
  have hpoly : (r / 4 * d) * Real.exp (-(r / 4 * d)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
  calc
    _ = |Real.exp t - 1| * |j| := by rw [← abs_mul, sub_mul, one_mul]
    _ ≤ (((r / 2) * s * d) * Real.exp (r / 2 * d)) * (C * Real.exp (-r * d)) :=
      mul_le_mul he hj (abs_nonneg _) (by positivity)
    _ = ((2 * C) * s * Real.exp (-(r / 4) * d)) * ((r / 4 * d) * Real.exp (-(r / 4 * d))) := by
      have hx : Real.exp (r / 2 * d) * Real.exp (-r * d) =
          Real.exp (-(r / 4) * d) * Real.exp (-(r / 4 * d)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = (r / 2 * s * d * C) * (Real.exp (r / 2 * d) * Real.exp (-r * d)) := by ring
        _ = _ := by rw [hx]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hpoly

/-- Uniform real-vector bound for an exponentially decaying rectangular
kernel whose coarse centers are an injective subset of the fine torus. -/
public theorem exponential_kernel_sq (hSchur : SchurTest.Stmt) {N : ℕ} [NeZero N]
    {Y : Type} [Fintype Y] (center : Y → TorusSite N) (hc : Function.Injective center)
    {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (A : Matrix (TorusSite N) Y ℝ)
    (hA : ∀ u y, |A u y| ≤ L * Real.exp (-r * torusDist u (center y)))
    (f : TorusSite N → ℝ) :
    (∑ y, (Aᵀ *ᵥ f) y ^ 2) ≤ (L * coerciveExpMass r) ^ 2 * ∑ u, f u ^ 2 := by
  classical
  let B := L * coerciveExpMass r
  have hB : 0 ≤ B := mul_nonneg hL (coerciveExpMass_pos hr).le
  have hrow (u : TorusSite N) : ∑ y, |A u y| * (1 : ℝ) ≤ B := by
    refine (Finset.sum_le_sum fun y _ => by simpa only [mul_one] using hA u y).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hL
    rw [← Finset.sum_image (f := fun z => Real.exp (-r * torusDist u z))
      (s := Finset.univ) (g := center) (fun _ _ _ _ he => hc he)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Real.exp_nonneg _).trans (coercive_sum_exp r hr u)
  have hcol (y : Y) : ∑ u, |A u y| * (1 : ℝ) ≤ B := by
    refine (Finset.sum_le_sum fun u _ => by simpa only [mul_one] using hA u y).trans ?_
    rw [← Finset.mul_sum]
    simp_rw [coercive_dist_comm _ (center y)]
    exact mul_le_mul_of_nonneg_left (coercive_sum_exp r hr (center y)) hL
  let g := Aᵀ *ᵥ f
  let n := ∑ y, g y ^ 2
  let m := ∑ u, f u ^ 2
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := hSchur (TorusSite N) Y A (fun _ => 1) (fun _ => 1) B B
    (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    (fun u => by simpa only [mul_one] using hrow u)
    (fun y => by simpa only [mul_one] using hcol y) f g
  have hid : f ⬝ᵥ (A *ᵥ g) = n := by
    rw [← transpose_transpose A, dotProduct_transpose_mulVec]
    simp only [g, n, dotProduct, sq]
  change n ≤ B ^ 2 * m
  rw [hid, abs_of_nonneg hn, ← sq, Real.sqrt_sq hB] at h
  by_cases hn' : 0 < n
  · have hs : n ^ 2 ≤ (B * Real.sqrt m * Real.sqrt n) ^ 2 := pow_le_pow_left₀ hn h 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt hn, sq] at hs
    apply le_of_mul_le_mul_right _ hn'
    simpa only [pow_two] using hs
  · exact (le_of_not_gt hn').trans (mul_nonneg (sq_nonneg _) hm)

/-- Schur's test on real and imaginary parts bounds the complex link. -/
public theorem exponential_kernel_complex_sq (hSchur : SchurTest.Stmt) {N : ℕ} [NeZero N]
    {Y : Type} [Fintype Y] (center : Y → TorusSite N) (hc : Function.Injective center)
    {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (A : Matrix (TorusSite N) Y ℝ)
    (hA : ∀ u y, |A u y| ≤ L * Real.exp (-r * torusDist u (center y)))
    (f : TorusSite N → ℂ) :
    vectorSq (act Aᵀ f) ≤ ENNReal.ofReal ((L * coerciveExpMass r) ^ 2) * vectorSq f := by
  have hre (i : Y) : (act Aᵀ f i).re = (Aᵀ *ᵥ fun j => (f j).re) i := by
    simp only [act, mulVec, dotProduct, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have him (i : Y) : (act Aᵀ f i).im = (Aᵀ *ᵥ fun j => (f j).im) i := by
    simp only [act, mulVec, dotProduct, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  have hs {ι : Type} [Fintype ι] (v : ι → ℝ) :
      ∑ i, ‖v i‖ₑ ^ 2 = ENNReal.ofReal (∑ i, v i ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [vectorSq_split (act Aᵀ f), vectorSq_split f, mul_add]
  simp_rw [hre, him]
  rw [hs (Aᵀ *ᵥ fun j => (f j).re), hs (Aᵀ *ᵥ fun j => (f j).im),
    hs (fun j => (f j).re), hs (fun j => (f j).im),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (exponential_kernel_sq hSchur center hc hr hL A hA _))
    (ENNReal.ofReal_le_ofReal (exponential_kernel_sq hSchur center hc hr hL A hA _))

end Phi44.Proofs.Transfers
