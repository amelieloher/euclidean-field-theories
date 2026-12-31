module

public import Phi44.Proofs.S7b.Fresh.Convolution
import Mathlib.Tactic.Linarith

/-!
# Locality of the one-index transfer response

The two terms of the response have different kernel products.
Summing the fast envelope first gives the decay of paper line 1600.
-/

open Finset

namespace Phi44.Proofs.Fresh

variable {N : ℕ} [NeZero N]

/-- The Hessian term in the response. -/
public theorem response_hessian_kernel {a r : ℝ} (ha : 0 < a) (hr : a < r)
    (x h p : TorusSite N) :
    (∑ i, kernel a x i * kernel r h i) * (∑ j, kernel a j p * kernel r h j) ≤
      coerciveExpMass (r - a) ^ 2 * (kernel (a / 4) x h * kernel (a / 4) h p) := by
  let R := coerciveExpMass (r - a)
  have hR : 0 ≤ R := (coerciveExpMass_pos (sub_pos.mpr hr)).le
  have hi : ∑ i, kernel a x i * kernel r h i ≤ R * kernel a x h := by
    have hc := kernel_convolve ha.le hr h x
    rw [kernel_comm a h x] at hc
    exact (by
      refine le_of_eq (sum_congr rfl fun i _ => ?_)
      rw [kernel_comm a x i, mul_comm] :
      (∑ i, kernel a x i * kernel r h i) ≤ ∑ i, kernel r h i * kernel a i x).trans hc
  have hj : ∑ j, kernel a j p * kernel r h j ≤ R * kernel a h p := by
    simp_rw [mul_comm (kernel a _ p)]
    exact kernel_convolve ha.le hr h p
  have hb (u v : TorusSite N) : kernel a u v ≤ kernel (a / 4) u v := kernel_anti (by linarith) _ _
  calc
    _ ≤ (R * kernel a x h) * (R * kernel a h p) :=
      mul_le_mul hi hj (sum_nonneg fun j _ => mul_nonneg (kernel_nonneg _ _ _) (kernel_nonneg _ _ _))
        (mul_nonneg hR (kernel_nonneg _ _ _))
    _ ≤ (R * kernel (a / 4) x h) * (R * kernel (a / 4) h p) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hb _ _) hR) (mul_le_mul_of_nonneg_left (hb _ _) hR)
        (mul_nonneg hR (kernel_nonneg _ _ _)) (mul_nonneg hR (kernel_nonneg _ _ _))
    _ = _ := by unfold R; ring

/-- The drift term in the response. -/
public theorem response_gradient_kernel {a r : ℝ} (ha : 0 < a) (hr : a < r)
    (x h p : TorusSite N) :
    (∑ i, kernel a x i * kernel (a / 2) i p) * (∑ j, kernel (a / 2) j p * kernel r h j) ≤
      (coerciveExpMass (a / 2) * coerciveExpMass (r - a / 2)) *
        (kernel (a / 4) x h * kernel (a / 4) h p) := by
  have hhalf : 0 < a / 2 := half_pos ha
  have hR : 0 ≤ coerciveExpMass (a / 2) := (coerciveExpMass_pos hhalf).le
  have hR' : 0 ≤ coerciveExpMass (r - a / 2) := (coerciveExpMass_pos (by linarith)).le
  have hi := kernel_convolve hhalf.le (show a / 2 < a by linarith) x p
  rw [show a - a / 2 = a / 2 by ring] at hi
  have hj : ∑ j, kernel (a / 2) j p * kernel r h j ≤
      coerciveExpMass (r - a / 2) * kernel (a / 2) h p := by
    simp_rw [mul_comm (kernel (a / 2) _ p)]
    exact kernel_convolve hhalf.le (by linarith) h p
  calc
    _ ≤ (coerciveExpMass (a / 2) * kernel (a / 2) x p) *
        (coerciveExpMass (r - a / 2) * kernel (a / 2) h p) :=
      mul_le_mul hi hj (sum_nonneg fun j _ => mul_nonneg (kernel_nonneg _ _ _) (kernel_nonneg _ _ _))
        (mul_nonneg hR (kernel_nonneg _ _ _))
    _ = (coerciveExpMass (a / 2) * coerciveExpMass (r - a / 2)) *
        (kernel (a / 2) x p * kernel (a / 2) h p) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hR hR')
      simpa only [show a / 4 + a / 4 = a / 2 by ring] using
        kernel_split (show 0 ≤ a / 4 by positivity) x h p

end Phi44.Proofs.Fresh
