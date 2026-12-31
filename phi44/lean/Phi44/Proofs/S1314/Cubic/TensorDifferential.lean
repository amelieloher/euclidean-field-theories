module

public import Phi44.Proofs.S1314.Cubic.WickTensor
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Derivatives of the symmetric cubic Wick kernel

The first derivative is a quadratic Wick polynomial. The third
derivative is six times the kernel, as used in lines 4800 and 4810.
-/

open Matrix Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

private def delta (x i : X) : ℝ := if x = i then 1 else 0

private theorem delta_sum (f : X → ℝ) (i : X) : ∑ x, delta i x * f x = f i := by
  simp only [delta, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

omit [Fintype X] [DecidableEq X] in
private theorem coord_hasFDeriv (i : X) (φ : X → ℝ) :
    HasFDerivAt (fun ψ : X → ℝ => ψ i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) i) φ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) i).hasFDerivAt

private theorem cubic_wick_three_deriv (C : Matrix X X ℝ) (i j k x : X) (φ : X → ℝ) :
    sitePartial x (wickProduct (fun x y => C x y) 3 ![i, j, k]) φ =
      delta x i * (φ j * φ k - C j k) + delta x j * (φ i * φ k - C i k) +
        delta x k * (φ i * φ j - C i j) := by
  have hw : wickProduct (fun x y => C x y) 3 ![i, j, k] =
      fun ψ => ψ i * ψ j * ψ k - C i j * ψ k - C i k * ψ j - C j k * ψ i :=
    funext (cubic_wick_three C i j k)
  rw [hw]
  have hi := coord_hasFDeriv i φ
  have hj := coord_hasFDeriv j φ
  have hk := coord_hasFDeriv k φ
  have h := ((((hi.mul hj).mul hk).sub (hk.const_mul (C i j))).sub (hj.const_mul (C i k))).sub
    (hi.const_mul (C j k))
  calc
    _ = _ := congrArg (fun L : (X → ℝ) →L[ℝ] ℝ => L (Pi.single x 1)) h.fderiv
    _ = _ := by
      simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Pi.single_apply, delta, Pi.mul_apply]
      simp only [show i = x ↔ x = i from eq_comm, show j = x ↔ x = j from eq_comm, show k = x ↔ x = k from eq_comm]
      ring

private theorem cubic_sitePartial_weighted_sum {I : Type} (l : Finset I) (w : I → ℝ)
    (F : I → (X → ℝ) → ℝ) (h : ∀ i ∈ l, Differentiable ℝ (F i)) (x : X) (φ : X → ℝ) :
    sitePartial x (fun ψ => ∑ i ∈ l, w i * F i ψ) φ = ∑ i ∈ l, w i * sitePartial x (F i) φ := by
  have hd : HasFDerivAt (fun ψ => ∑ i ∈ l, w i * F i ψ) (∑ i ∈ l, w i • fderiv ℝ (F i) φ) φ :=
    HasFDerivAt.fun_sum fun i hi => ((h i hi φ).hasFDerivAt).const_mul _
  unfold sitePartial
  rw [hd.fderiv, _root_.sum_apply]
  rfl

/-- The derivative of the cubic polynomial is a sum of quadratic Wick
products with one kernel leg fixed at the derivative site. -/
public theorem cubic_wickTensor_first (C : Matrix X X ℝ) (K : X × X × X → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k))
    (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    (x : X) (φ : X → ℝ) :
    sitePartial x (cubicWickTensor C K) φ = 3 * ∑ i, ∑ j, K (x, i, j) * (φ i * φ j - C i j) := by
  let W (p : X × X × X) (ψ : X → ℝ) := wickProduct (fun x y => C x y) 3 ![p.1, p.2.1, p.2.2] ψ
  have hd (p : X × X × X) (_ : p ∈ (univ : Finset _)) : Differentiable ℝ (W p) := by
    have he : W p = fun φ => φ p.1 * φ p.2.1 * φ p.2.2 - C p.1 p.2.1 * φ p.2.2 -
        C p.1 p.2.2 * φ p.2.1 - C p.2.1 p.2.2 * φ p.1 :=
      funext (cubic_wick_three C p.1 p.2.1 p.2.2)
    rw [he]
    fun_prop
  change sitePartial x (fun ψ => ∑ p, K p * W p ψ) φ = _
  rw [cubic_sitePartial_weighted_sum _ K W hd]
  have he (p : X × X × X) : sitePartial x (W p) φ =
      delta x p.1 * (φ p.2.1 * φ p.2.2 - C p.2.1 p.2.2) +
      delta x p.2.1 * (φ p.1 * φ p.2.2 - C p.1 p.2.2) +
      delta x p.2.2 * (φ p.1 * φ p.2.1 - C p.1 p.2.1) :=
    cubic_wick_three_deriv C _ _ _ _ _
  simp only [he, mul_add, sum_add_distrib, Fintype.sum_prod_type]
  let Q (i j : X) := φ i * φ j - C i j
  change (∑ i, ∑ j, ∑ k, K (i, j, k) * (delta x i * Q j k)) +
    (∑ i, ∑ j, ∑ k, K (i, j, k) * (delta x j * Q i k)) +
    (∑ i, ∑ j, ∑ k, K (i, j, k) * (delta x k * Q i j)) = _
  have g₁ : (∑ i, ∑ j, ∑ k, K (i, j, k) * (delta x i * Q j k)) =
      ∑ j, ∑ k, K (x, j, k) * Q j k := by
    simp_rw [mul_left_comm (K _) (delta _ _), ← mul_sum, delta_sum]
  have g₂ : (∑ i, ∑ j, ∑ k, K (i, j, k) * (delta x j * Q i k)) =
      ∑ j, ∑ k, K (x, j, k) * Q j k := by
    simp_rw [mul_left_comm (K _) (delta _ _), ← mul_sum, delta_sum, h₁ x]
  have g₃ : (∑ i, ∑ j, ∑ k, K (i, j, k) * (delta x k * Q i j)) =
      ∑ j, ∑ k, K (x, j, k) * Q j k := by
    have h₃ (i j : X) : K (i, j, x) = K (x, i, j) := (h₂ i x j).trans (h₁ x i j)
    simp_rw [mul_left_comm (K _) (delta _ _), delta_sum, h₃]
  rw [g₁, g₂, g₃]
  change _ = 3 * ∑ i, ∑ j, K (x, i, j) * Q i j
  ring

private theorem cubic_wick_quad_deriv (C : Matrix X X ℝ) (i j x : X) (φ : X → ℝ) :
    sitePartial x (fun ψ => ψ i * ψ j - C i j) φ =
      delta x i * φ j + delta x j * φ i := by
  have h := ((coord_hasFDeriv i φ).mul (coord_hasFDeriv j φ)).sub_const (C i j)
  calc
    _ = _ := congrArg (fun L : (X → ℝ) →L[ℝ] ℝ => L (Pi.single x 1)) h.fderiv
    _ = _ := by
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Pi.single_apply, delta]
      simp only [show i = x ↔ x = i from eq_comm, show j = x ↔ x = j from eq_comm]
      ring

/-- The second derivative is a linear form with two legs fixed. -/
public theorem cubic_wickTensor_second_entry (C : Matrix X X ℝ) (K : X × X × X → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k))
    (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    (x y : X) (φ : X → ℝ) :
    sitePartial y (sitePartial x (cubicWickTensor C K)) φ = 6 * ∑ z, K (x, y, z) * φ z := by
  rw [funext (cubic_wickTensor_first C K h₁ h₂ x)]
  let F (p : X × X) (φ : X → ℝ) := φ p.1 * φ p.2 - C p.1 p.2
  have hh : (fun ψ : X → ℝ => 3 * ∑ i, ∑ j, K (x, i, j) * (ψ i * ψ j - C i j)) =
      (fun ψ => ∑ p : X × X, (3 * K (x, p.1, p.2)) * F p ψ) := by
    funext ψ
    change 3 * (∑ i : X, ∑ j : X, K (x, i, j) * F (i, j) ψ) = _
    simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  rw [hh]
  rw [cubic_sitePartial_weighted_sum]
  · have he (p : X × X) : sitePartial y (F p) φ = delta y p.1 * φ p.2 + delta y p.2 * φ p.1 :=
      cubic_wick_quad_deriv C _ _ _ _
    simp only [he, Fintype.sum_prod_type, mul_add, sum_add_distrib, delta, ite_mul, mul_ite, one_mul,
      zero_mul, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true, h₂ x y]
    simp only [mul_assoc, ← mul_sum]
    ring
  · intro p _
    dsimp [F]
    fun_prop

/-- The third derivative is independent of the field and has the
usual factor of `3!`. -/
public theorem cubic_wickTensor_third_entry (C : Matrix X X ℝ) (K : X × X × X → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k))
    (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    (x y z : X) (φ : X → ℝ) :
    sitePartial z (sitePartial y (sitePartial x (cubicWickTensor C K))) φ = 6 * K (x, y, z) := by
  rw [funext (cubic_wickTensor_second_entry C K h₁ h₂ x y)]
  simp only [mul_sum, ← mul_assoc]
  rw [cubic_sitePartial_weighted_sum (w := fun i => 6 * K (x, y, i))]
  · have he (i : X) : sitePartial z (fun ψ => ψ i) φ = delta z i := by
      unfold sitePartial delta
      rw [(coord_hasFDeriv i φ).fderiv]
      simp only [ContinuousLinearMap.proj_apply, Pi.single_apply, show i = z ↔ z = i from eq_comm]
    simp only [he, mul_assoc]
    rw [← mul_sum]
    congr 1
    rw [show (∑ i, K (x, y, i) * delta z i) = ∑ i, delta z i * K (x, y, i) from
      sum_congr rfl fun i _ => mul_comm _ _, delta_sum]
  · intro i _
    fun_prop

end Phi44.Proofs
