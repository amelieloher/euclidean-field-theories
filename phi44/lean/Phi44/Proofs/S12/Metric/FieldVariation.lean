module

public import Phi44.Defs.S7b.HelfferSjostrand
public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Entrywise field variation of the transfer form

The derivative estimate in (e.Qhyp), paper line 3935, bounds the
difference between the values at a field and at zero as in lines 3941–3943.
-/

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs

private theorem abs_mul_exp_half_le (a b : ℝ) :
    a * Real.exp (b / 2) ≤ Real.exp a + Real.exp b := by
  have ha' : a ≤ 2 * Real.exp (a / 2) := by
    linarith only [Real.add_one_le_exp (a / 2)]
  have he (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  calc
    a * Real.exp (b / 2) ≤ (2 * Real.exp (a / 2)) * Real.exp (b / 2) :=
      mul_le_mul_of_nonneg_right ha' (Real.exp_nonneg _)
    _ ≤ Real.exp (a / 2) ^ 2 + Real.exp (b / 2) ^ 2 := by
      nlinarith only [sq_nonneg (Real.exp (a / 2) - Real.exp (b / 2))]
    _ = _ := by rw [he, he]

private theorem transfer_fderiv_field {X : Type*} [Fintype X] [DecidableEq X]
    (f : (X → ℝ) → ℝ) (φ v : X → ℝ) :
    fderiv ℝ f φ v = ∑ u, v u * sitePartial u f φ := by
  have hv : (∑ u, v u • Pi.single u (1 : ℝ)) = v := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, sitePartial]

private theorem transfer_along_segment {X : Type*} [Fintype X] [DecidableEq X]
    (f : (X → ℝ) → ℝ) (hf : Differentiable ℝ f) (φ : X → ℝ) (B : X → ℝ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u, |sitePartial u f (t • φ)| ≤ B u) :
    |f φ - f 0| ≤ ∑ u, |φ u| * B u := by
  let L : ℝ → (X → ℝ) := fun t => t • φ
  have hL (t : ℝ) : HasDerivAt L φ t := by
    simpa [L] using (hasDerivAt_id t).smul_const φ
  have hD (t : ℝ) : HasDerivAt (fun t => f (L t)) (fderiv ℝ f (L t) φ) t :=
    (hf (L t)).hasFDerivAt.comp_hasDerivAt t (hL t)
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hD t).hasDerivWithinAt)
    (C := ∑ u, |φ u| * B u) (fun t ht => by
      rw [Real.norm_eq_abs, transfer_fderiv_field]
      calc
        |∑ u, φ u * sitePartial u f (L t)| ≤ ∑ u, |φ u * sitePartial u f (L t)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := Finset.sum_le_sum fun u _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hB t ⟨ht.1, ht.2.le⟩ u) (abs_nonneg _))
  simpa only [L, one_smul, zero_smul, Real.norm_eq_abs] using he

private theorem transfer_envGrowth_radial {N k : ℕ} [NeZero N] (r : ℝ)
    (xs : Fin k → TorusSite N) (φ : TorusField N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    envGrowth r 1 xs (fun x => (t • φ) x / 2) ≤ envGrowth r 1 xs (fun x => φ x / 2) := by
  simp only [envGrowth, Pi.one_apply, one_mul]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
  have hx : |(t • φ) x / 2| ≤ |φ x / 2| := by
    rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  exact add_le_add_right hx _

private theorem transfer_envGrowth_contract {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r)
    (φ : TorusField N) (x y : TorusSite N) :
    (∑ u, |φ u| * envGrowth r 1 ![u, x, y] (fun w => φ w / 2)) ≤
      (2 * convexExpMass r) * envGrowth r 1 ![x, y] φ := by
  let K := fun z u : TorusSite N => Real.exp (-r * torusDist z u)
  have hK (z u) : 0 ≤ K z u := Real.exp_nonneg _
  let W := fun z : TorusSite N => Real.exp (-r * (torusDist z x + torusDist z y))
  have hW (z) : 0 ≤ W z := Real.exp_nonneg _
  have hleft : (∑ u, |φ u| * envGrowth r 1 ![u, x, y] (fun w => φ w / 2)) =
      ∑ z, W z * ∑ u, ∑ w, K z u * K z w * (|φ u| * Real.exp (|φ w| / 2)) := by
    simp only [envGrowth, Pi.one_apply, one_mul, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    change |φ u| * (Real.exp (-r * (torusDist z u + torusDist z x + torusDist z y)) *
      Real.exp (-r * torusDist z w + |φ w / 2|)) = _
    simp only [K, W, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show -r * (torusDist z u + torusDist z x + torusDist z y) =
      -r * (torusDist z x + torusDist z y) + -r * torusDist z u by ring]
    rw [Real.exp_add, Real.exp_add (-r * torusDist z w)]
    ring
  have hright : envGrowth r 1 ![x, y] φ = ∑ z, W z * ∑ w, K z w * Real.exp |φ w| := by
    simp only [envGrowth, Pi.one_apply, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, K, W, Real.exp_add]
  rw [hleft, hright, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have hsum : ∑ u, K z u ≤ convexExpMass r := convex_sum_exp r hr z
  have hpos : 0 ≤ ∑ u, K z u * Real.exp |φ u| :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hK z u) (Real.exp_nonneg _)
  calc
    _ ≤ W z * ∑ u, ∑ w, K z u * K z w * (Real.exp |φ u| + Real.exp |φ w|) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum fun w _ => ?_) (hW z)
      exact mul_le_mul_of_nonneg_left (abs_mul_exp_half_le _ _)
        (mul_nonneg (hK z u) (hK z w))
    _ = W z * (2 * (∑ u, K z u) * ∑ w, K z w * Real.exp |φ w|) := by
      refine congrArg (W z * ·) ?_
      have hswap : (∑ u, ∑ w, K z u * K z w * Real.exp |φ u|) =
          ∑ u, ∑ w, K z u * K z w * Real.exp |φ w| := by
        calc
          _ = ∑ w, ∑ u, K z u * K z w * Real.exp |φ u| := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
      rw [show (∑ u, ∑ w, K z u * K z w * (Real.exp |φ u| + Real.exp |φ w|)) =
          (∑ u, ∑ w, K z u * K z w * Real.exp |φ u|) +
            (∑ u, ∑ w, K z u * K z w * Real.exp |φ w|) by
        simp only [mul_add, Finset.sum_add_distrib], hswap, ← two_mul, mul_assoc]
      refine congrArg (2 * ·) ?_
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ ≤ _ := by
      calc
        _ ≤ W z * (2 * convexExpMass r * ∑ w, K z w * Real.exp |φ w|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) hpos) (hW z)
        _ = _ := by ring

/-- The entrywise difference bound of paper lines 3941–3943.
The envelope keeps the derivative rate because the two fine sites carrying field
factors are summed against the same center of the envelope. -/
public theorem transfer_field_variation {N : ℕ} [NeZero N] {r B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (x y : TorusSite N) (f : TorusField N → ℝ)
    (hf : Differentiable ℝ f)
    (hpartial : ∀ φ u, |sitePartial u f φ| ≤
      B * envGrowth r 1 ![u, x, y] (fun w => φ w / 2)) (φ : TorusField N) :
    |f φ - f 0| ≤ (2 * convexExpMass r * B) * envGrowth r 1 ![x, y] φ := by
  refine (transfer_along_segment f hf φ (fun u =>
    B * envGrowth r 1 ![u, x, y] (fun w => φ w / 2)) (fun t ht u =>
      (hpartial (t • φ) u).trans (mul_le_mul_of_nonneg_left
        (transfer_envGrowth_radial r ![u, x, y] φ ht) hB))).trans ?_
  calc
    _ = B * ∑ u, |φ u| * envGrowth r 1 ![u, x, y] (fun w => φ w / 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ _ := by
      calc
        _ ≤ B * ((2 * convexExpMass r) * envGrowth r 1 ![x, y] φ) :=
          mul_le_mul_of_nonneg_left (transfer_envGrowth_contract hr φ x y) hB
        _ = _ := by ring

private theorem transfer_envGrowth_integral {N : ℕ} [NeZero N] {r E : ℝ} (hr : 0 < r)
    (μ : Measure (TorusField N))
    (hExp : ∀ u : TorusSite N, Integrable (fun φ => Real.exp |φ u|) μ)
    (hE : ∀ u : TorusSite N, ∫ φ, Real.exp |φ u| ∂μ ≤ E) (x y : TorusSite N) :
    Integrable (fun φ => envGrowth r 1 ![x, y] φ) μ ∧
      ∫ φ, envGrowth r 1 ![x, y] φ ∂μ ≤
        (E * convexExpMass r * convexExpMass (r / 2)) * Real.exp (-(r / 2) * torusDist x y) := by
  let K := fun z u : TorusSite N => Real.exp (-r * torusDist z u)
  let W := fun z : TorusSite N => Real.exp (-r * (torusDist z x + torusDist z y))
  have hK (z u) : 0 ≤ K z u := Real.exp_nonneg _
  have hW (z) : 0 ≤ W z := Real.exp_nonneg _
  have hE0 : 0 ≤ E := (integral_nonneg_of_ae (ae_of_all μ fun φ => Real.exp_nonneg |φ x|)).trans (hE x)
  have heq (φ : TorusField N) : envGrowth r 1 ![x, y] φ = ∑ z, W z * ∑ u, K z u * Real.exp |φ u| := by
    simp only [envGrowth, Pi.one_apply, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, K, W, Real.exp_add]
  have hi (z : TorusSite N) : Integrable (fun φ => ∑ u, K z u * Real.exp |φ u|) μ :=
    integrable_finsetSum _ (fun u _ => (hExp u).const_mul _)
  have hj (z : TorusSite N) : Integrable (fun φ => W z * ∑ u, K z u * Real.exp |φ u|) μ :=
    (hi z).const_mul _
  have hsum (z : TorusSite N) : ∫ φ, (∑ u, K z u * Real.exp |φ u|) ∂μ ≤ E * convexExpMass r := by
    rw [integral_finsetSum _ (fun u _ => (hExp u).const_mul _)]
    simp only [integral_const_mul]
    calc
      _ ≤ ∑ u, K z u * E :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hE u) (hK z u)
      _ ≤ _ := by
        rw [← Finset.sum_mul, mul_comm E]
        exact mul_le_mul_of_nonneg_right (convex_sum_exp r hr z) hE0
  have hWs : ∑ z, W z ≤ convexExpMass (r / 2) * Real.exp (-(r / 2) * torusDist x y) := by
    calc
      _ ≤ ∑ z, Real.exp (-(r / 2) * torusDist x z) * Real.exp (-(r / 2) * torusDist x y) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hdist := convex_dist_triangle x z y
        rw [torusDist_comm x z] at hdist ⊢
        have hzy : 0 ≤ torusDist z y := Real.sqrt_nonneg _
        nlinarith only [mul_nonneg hr.le hzy, mul_le_mul_of_nonneg_left hdist hr.le]
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (convex_sum_exp (r / 2) (by positivity) x) (Real.exp_nonneg _)
  simp_rw [heq]
  refine ⟨integrable_finsetSum _ (fun z _ => hj z), ?_⟩
  rw [integral_finsetSum _ (fun z _ => hj z)]
  simp only [integral_const_mul]
  calc
    _ ≤ ∑ z, W z * (E * convexExpMass r) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hsum z) (hW z)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have h := mul_le_mul_of_nonneg_right hWs (mul_nonneg hE0 (convexExpMass_pos hr).le)
      convert h using 1
      ring

/-- The averaged entry bound of paper line 3945, from single-site exponential
moments. It also proves integrability of the entry before taking its mean. -/
public theorem transfer_field_variation_mean {N : ℕ} [NeZero N] {r B E : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (x y : TorusSite N) (f : TorusField N → ℝ)
    (hf : Differentiable ℝ f)
    (hpartial : ∀ φ u, |sitePartial u f φ| ≤
      B * envGrowth r 1 ![u, x, y] (fun w => φ w / 2))
    (μ : Measure (TorusField N)) [IsProbabilityMeasure μ]
    (hExp : ∀ u : TorusSite N, Integrable (fun φ => Real.exp |φ u|) μ)
    (hE : ∀ u : TorusSite N, ∫ φ, Real.exp |φ u| ∂μ ≤ E) :
    Integrable f μ ∧
      |(∫ φ, f φ ∂μ) - f 0| ≤
        (2 * convexExpMass r * B) * (E * convexExpMass r * convexExpMass (r / 2)) *
          Real.exp (-(r / 2) * torusDist x y) := by
  let D := 2 * convexExpMass r * B
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num) (convexExpMass_pos hr).le) hB
  have h := transfer_envGrowth_integral hr μ hExp hE x y
  have hi : Integrable (fun φ => f φ - f 0) μ :=
    (h.1.const_mul D).mono' (hf.continuous.sub continuous_const).aestronglyMeasurable
      (ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact transfer_field_variation hr hB x y f hf hpartial φ)
  have hfInt : Integrable f μ := by
    have he : (fun φ => (f φ - f 0) + f 0) = f := by funext φ; exact sub_add_cancel _ _
    rw [← he]
    exact hi.add (integrable_const (f 0))
  refine ⟨hfInt, ?_⟩
  have heq : ∫ φ, (f φ - f 0) ∂μ = (∫ φ, f φ ∂μ) - f 0 := by
    rw [integral_sub hfInt (integrable_const _), integral_const]
    simp
  rw [← heq, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ φ, ‖f φ - f 0‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ φ, D * envGrowth r 1 ![x, y] φ ∂μ := integral_mono hi.norm (h.1.const_mul D) fun φ => by
      rw [Real.norm_eq_abs]
      exact transfer_field_variation hr hB x y f hf hpartial φ
    _ ≤ _ := by
      rw [integral_const_mul]
      calc
        _ ≤ D * ((E * convexExpMass r * convexExpMass (r / 2)) *
            Real.exp (-(r / 2) * torusDist x y)) := mul_le_mul_of_nonneg_left h.2 hD
        _ = _ := by ring

end Phi44.Proofs
