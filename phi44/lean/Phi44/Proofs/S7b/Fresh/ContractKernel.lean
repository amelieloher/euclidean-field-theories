module

public import Phi44.Proofs.S7b.Fresh.Convolution
import Mathlib.Tactic.Linarith

/-!
# Contracting the kernels of the transported observable

First sum the two row indices of the form. A faster kernel at its centre
allows the remaining exponential factors to be moved to the fixed
root of the term.
-/

open Finset

namespace Phi44.Proofs.Fresh

variable {N : ℕ} [NeZero N]

/-- Contract the two row indices of a local kernel with two columns. -/
public theorem contract_two_kernel {r s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hrs : s < r) (hrt : t < r)
    (M : TorusSite N → ℝ) (hM : ∀ e, 0 ≤ M e) (h p : TorusSite N) :
    ∑ x, ∑ u, kernel s h x * (∑ e, M e * kernel r e x * kernel r e u) * kernel t u p ≤
      (coerciveExpMass (r - s) * coerciveExpMass (r - t)) *
        ∑ e, M e * kernel s h e * kernel t e p := by
  let R := coerciveExpMass (r - s)
  let S := coerciveExpMass (r - t)
  have hR : 0 ≤ R := (coerciveExpMass_pos (sub_pos.mpr hrs)).le
  have hS : 0 ≤ S := (coerciveExpMass_pos (sub_pos.mpr hrt)).le
  have h₁ (e : TorusSite N) : (∑ x, kernel s h x * kernel r e x) ≤ R * kernel s h e := by
    have hc := kernel_convolve hs hrs e h
    rw [kernel_comm s e h] at hc
    exact (by
      refine le_of_eq (sum_congr rfl fun x _ => ?_)
      rw [kernel_comm s h x, mul_comm] :
      (∑ x, kernel s h x * kernel r e x) ≤ ∑ x, kernel r e x * kernel s x h).trans hc
  have h₂ (e : TorusSite N) := kernel_convolve ht hrt e p
  calc
    _ = ∑ e, M e * (∑ x, kernel s h x * kernel r e x) * ∑ u, kernel r e u * kernel t u p := by
      simp only [mul_sum, sum_mul]
      let F (e x u : TorusSite N) :=
        kernel s h x * (M e * kernel r e x * kernel r e u) * kernel t u p
      change ∑ x, ∑ u, ∑ e, F e x u =
        ∑ e, ∑ u, ∑ x, M e * (kernel s h x * kernel r e x) * (kernel r e u * kernel t u p)
      calc
        _ = ∑ x, ∑ e, ∑ u, F e x u := sum_congr rfl fun x _ => sum_comm
        _ = ∑ e, ∑ x, ∑ u, F e x u := sum_comm
        _ = ∑ e, ∑ u, ∑ x, F e x u := sum_congr rfl fun e _ => sum_comm
        _ = _ := sum_congr rfl fun e _ => sum_congr rfl fun u _ => sum_congr rfl fun x _ => by unfold F; ring
    _ ≤ ∑ e, M e * (R * kernel s h e) * (S * kernel t e p) := by
      refine sum_le_sum fun e _ => ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h₁ e) (hM e)) (h₂ e)
        (sum_nonneg fun u _ => mul_nonneg (kernel_nonneg _ _ _) (kernel_nonneg _ _ _))
        (mul_nonneg (hM e) (mul_nonneg hR (kernel_nonneg _ _ _)))
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun e _ => by unfold R S; ring

/-- Move two terminal factors to the root and sum their common centre. -/
public theorem weighted_two_kernel {r s t u v l : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hus : u ≤ s) (hvt : v ≤ t) (hdec : 0 < r - (l + u + v))
    (M : TorusSite N → ℝ) (hM : ∀ e, 0 ≤ M e)
    (hmove : ∀ e h, M e ≤ Real.exp (l * torusDist h e) * M h)
    (h p q : TorusSite N) :
    ∑ e, M e * kernel r h e * kernel s e p * kernel t e q ≤
      coerciveExpMass (r - (l + u + v)) * (M h * kernel u h p * kernel v h q) := by
  let c := M h * kernel u h p * kernel v h q
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (hM h) (kernel_nonneg _ _ _)) (kernel_nonneg _ _ _)
  have hshift_s (e : TorusSite N) :
      kernel s e p ≤ Real.exp (u * torusDist h e) * kernel u h p := by
    rw [coercive_dist_comm h e]
    exact (kernel_anti hus _ _).trans (kernel_move hu e h p)
  have hshift_t (e : TorusSite N) :
      kernel t e q ≤ Real.exp (v * torusDist h e) * kernel v h q := by
    rw [coercive_dist_comm h e]
    exact (kernel_anti hvt _ _).trans (kernel_move hv e h q)
  calc
    _ ≤ ∑ e, (Real.exp (l * torusDist h e) * M h) * kernel r h e *
        (Real.exp (u * torusDist h e) * kernel u h p) *
        (Real.exp (v * torusDist h e) * kernel v h q) := by
      refine sum_le_sum fun e _ => ?_
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right (hmove e h) (kernel_nonneg _ _ _)) (hshift_s e)
          (kernel_nonneg _ _ _) (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hM _)) (kernel_nonneg _ _ _)))
        (hshift_t e) (kernel_nonneg _ _ _)
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hM _)) (kernel_nonneg _ _ _))
          (mul_nonneg (Real.exp_nonneg _) (kernel_nonneg _ _ _)))
    _ = (∑ e, kernel (r - (l + u + v)) h e) * c := by
      rw [sum_mul]
      refine sum_congr rfl fun e _ => ?_
      unfold c
      rw [show (Real.exp (l * torusDist h e) * M h) * kernel r h e *
            (Real.exp (u * torusDist h e) * kernel u h p) *
            (Real.exp (v * torusDist h e) * kernel v h q) =
          (kernel r h e * (Real.exp (l * torusDist h e) * Real.exp (u * torusDist h e) *
              Real.exp (v * torusDist h e))) * (M h * kernel u h p * kernel v h q) by ring]
      rw [← Real.exp_add, ← Real.exp_add, ← add_mul, ← add_mul, kernel_mul_growth]
    _ ≤ _ := mul_le_mul_of_nonneg_right (kernel_row hdec h) hc

/-- Move a single terminal while summing its envelope centre. -/
public theorem weighted_one_kernel {r s u l : ℝ} (hu : 0 ≤ u) (hus : u ≤ s)
    (hdec : 0 < r - (l + u)) (M : TorusSite N → ℝ) (hM : ∀ e, 0 ≤ M e)
    (hmove : ∀ e h, M e ≤ Real.exp (l * torusDist h e) * M h)
    (h p : TorusSite N) :
    ∑ e, M e * kernel r h e * kernel s e p ≤
      coerciveExpMass (r - (l + u)) * (M h * kernel u h p) := by
  have hx := weighted_two_kernel hu (le_refl (0 : ℝ)) hus le_rfl
    (by simpa only [add_zero] using hdec) M hM hmove h p h
  simpa only [kernel, neg_zero, zero_mul, Real.exp_zero, mul_one, add_zero] using hx

end Phi44.Proofs.Fresh
