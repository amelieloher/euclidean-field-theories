module

public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.Tactic.Ring

/-!
# Averaging the growing envelope at a centered law

Uniform one-site exponential moments remove the growing factor in
the Taylor remainder in paper line 1493.
-/

open MeasureTheory Finset

namespace Phi44.Proofs.Ord24

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

/-- Averaging an entry bound using one exponential moment per site. -/
public theorem averageAtZero {k : ℕ} {r B E n : ℝ} (hB : 0 ≤ B) (hn : 0 ≤ n) (hr : 0 < r)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x) (ys : Fin k → TorusSite N)
    {F : TorusField N → ℝ} (hF : Integrable F μ)
    (hdom : ∀ z, |F z| ≤ B * envGrowth r w ys (n • z))
    (he : ∀ x, Integrable (fun z => Real.exp (n * |z x|)) μ)
    (hmean : ∀ x, (∫ z, Real.exp (n * |z x|) ∂μ) ≤ E) :
    |∫ z, F z ∂μ| ≤ E * B * convexExpMass r * env r w ys := by
  let a := fun x => w x * Real.exp (-r * ∑ i, torusDist x (ys i))
  let q := fun x u : TorusSite N => Real.exp (-r * torusDist x u)
  have heq (z : TorusField N) :
      envGrowth r w ys (n • z) = ∑ x, a x * ∑ u, q x u * Real.exp (n * |z u|) := by
    unfold envGrowth a q
    simp only [Real.exp_add, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hn]
  have hi (x : TorusSite N) : Integrable (fun z => ∑ u, q x u * Real.exp (n * |z u|)) μ :=
    integrable_finsetSum _ (fun u _ => (he u).const_mul _)
  have henv : Integrable (fun z => B * envGrowth r w ys (n • z)) μ := by
    simp only [heq]
    exact (integrable_finsetSum _ fun x _ => (hi x).const_mul (a x)).const_mul B
  calc
    _ ≤ ∫ z, |F z| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
    _ ≤ ∫ z, B * envGrowth r w ys (n • z) ∂μ := integral_mono hF.abs henv hdom
    _ = B * ∑ x, a x * ∑ u, q x u * ∫ z, Real.exp (n * |z u|) ∂μ := by
      simp only [heq, integral_const_mul, integral_finsetSum _ (fun x _ => (hi x).const_mul (a x)),
        integral_finsetSum _ (fun u _ => (he u).const_mul (q _ u))]
    _ ≤ B * ∑ x, a x * ∑ u, q x u * (E) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hB
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hmean u) (Real.exp_nonneg _))
        (mul_nonneg (hw x) (Real.exp_nonneg _))
    _ ≤ _ := by
      have hE : 0 ≤ E := by
        let x : TorusSite N := 0
        exact (integral_nonneg (fun _ => Real.exp_nonneg _)).trans (hmean x)
      have hmass (x : TorusSite N) : ∑ u, q x u * E ≤ convexExpMass r * E := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (convex_sum_exp r hr x) hE
      calc
        _ ≤ B * ∑ x, a x * (convexExpMass r * E) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmass x)
            (mul_nonneg (hw x) (Real.exp_nonneg _))) hB
        _ = _ := by
          simp only [← sum_mul, env, a]
          ring

end Phi44.Proofs.Ord24
