module

public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Exponential summation for the residual covariance

P2:L3842–3846. Sum the covariance kernel against a localized derivative and
apply weighted Cauchy–Schwarz to the second derivative.
-/

public section

namespace SigmaModel.DelReverseResidualBias

open CompactLocalCentres

private theorem kernel_mul_le {R : ℕ} {a k s : ℝ} (hsa : 2 * s ≤ a)
    (hsk : 2 * s ≤ k) (hs : 0 ≤ s) (o x y : Site R R) :
    Real.exp (-k * siteDist x y) * Real.exp (-a * siteDist o x) ≤
      Real.exp (-s * siteDist x y) * Real.exp (-s * siteDist o y) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht : (siteDist o y : ℝ) ≤ (siteDist o x : ℝ) + siteDist x y := by
    exact_mod_cast siteDist_triangle o x y
  have h₁ := mul_le_mul_of_nonneg_right hsa (show 0 ≤ (siteDist o x : ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hsk (show 0 ≤ (siteDist x y : ℝ) by positivity)
  linarith [mul_le_mul_of_nonneg_left ht hs, show 0 ≤ s * siteDist o x by positivity]

/-- Collapse an exponentially localized convolution with nonnegative square-root data.
The row bound at the reduced rate includes any multiplicity in the map from indices to sites. -/
theorem weighted_covariance_sum {R : ℕ} {ι : Type*} [Fintype ι]
    (pos : ι → Site R R) (o : Site R R) {a k s u B K : ℝ}
    (hsa : 2 * s ≤ a) (hsk : 2 * s ≤ k) (hu : 0 ≤ u) (hus : u ≤ s)
    (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hrow : ∀ y, ∑ x, Real.exp (-s * siteDist (pos x) y) ≤ B)
    (f g : ι → ℝ) (hf : ∀ x, f x ≤ K * Real.exp (-a * siteDist o (pos x)))
    (hf₀ : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    (∑ x, ∑ y, Real.exp (-k * siteDist (pos x) (pos y)) * f x * Real.sqrt (g y)) ^ 2 ≤
      K ^ 2 * B ^ 3 * (∑ y, Real.exp (-u * siteDist o (pos y)) * g y) := by
  let w (y : ι) := Real.exp (-s * siteDist o (pos y))
  have hsum : ∑ y, w y ≤ B := by
    simp only [w, SquareTorus.siteDist_comm o]
    exact hrow o
  have hdec (y : ι) : w y ≤ Real.exp (-u * siteDist o (pos y)) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hus) (by positivity))
  have hinner (y : ι) :
      (∑ x, Real.exp (-k * siteDist (pos x) (pos y)) * f x) ≤ K * B * w y := by
    calc
      _ ≤ ∑ x, K * (Real.exp (-s * siteDist (pos x) (pos y)) * w y) := by
        refine Finset.sum_le_sum fun x _ => ?_
        calc
          _ ≤ Real.exp (-k * siteDist (pos x) (pos y)) *
              (K * Real.exp (-a * siteDist o (pos x))) :=
            mul_le_mul_of_nonneg_left (hf x) (Real.exp_nonneg _)
          _ = K * (Real.exp (-k * siteDist (pos x) (pos y)) *
              Real.exp (-a * siteDist o (pos x))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (kernel_mul_le hsa hsk (hu.trans hus) o (pos x) (pos y)) hK
      _ ≤ _ := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hrow (pos y)) (Real.exp_nonneg _)) hK
  have hlinear : (∑ x, ∑ y,
      Real.exp (-k * siteDist (pos x) (pos y)) * f x * Real.sqrt (g y)) ≤
        K * B * (∑ y, w y * Real.sqrt (g y)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by
      rw [← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hinner y) (Real.sqrt_nonneg _)
  have hwg : ∑ y, w y * g y ≤ ∑ y, Real.exp (-u * siteDist o (pos y)) * g y :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hdec y) (hg y)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => Real.sqrt (w y))
    (fun y => Real.sqrt (w y) * Real.sqrt (g y))
  have hw (y : ι) : 0 ≤ w y := Real.exp_nonneg _
  simp only [← mul_assoc, Real.mul_self_sqrt (hw _), mul_pow, Real.sq_sqrt (hw _),
    Real.sq_sqrt (hg _)] at hcs
  have h : 0 ≤ ∑ x, ∑ y,
      Real.exp (-k * siteDist (pos x) (pos y)) * f x * Real.sqrt (g y) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hf₀ x)) (Real.sqrt_nonneg _)
  calc
    _ ≤ (K * B * (∑ y, w y * Real.sqrt (g y))) ^ 2 := pow_le_pow_left₀ h hlinear 2
    _ = (K * B) ^ 2 * (∑ y, w y * Real.sqrt (g y)) ^ 2 := by ring
    _ ≤ (K * B) ^ 2 * (B * ∑ y, Real.exp (-u * siteDist o (pos y)) * g y) := by
      refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (sq_nonneg _)
      exact mul_le_mul hsum hwg (Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (hg y)) hB
    _ = _ := by ring

end SigmaModel.DelReverseResidualBias
