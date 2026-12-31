module

public import Phi44.Proofs.S7b.Fresh.LocalKernel
import Phi44.Proofs.S7b.Fresh.ContractKernel
import Mathlib.Tactic.Linarith

/-!
# Local kernels for the differentiated transported entry

The derivative hitting the form retains a kernel at its derivative site.
The derivative hitting a transfer column first attaches the form to that
column's coarse centre. Both estimates then place the moment at the
derivative site.
-/

open Finset

namespace Phi44.Proofs.Fresh

variable {N : ℕ} [NeZero N]

/-- The product rule term with the derivative on the form. -/
public theorem form_derivative_kernel {a r : ℝ} (ha : 0 < a) (hr : 2 * a < r)
    (M : TorusSite N → ℝ) (hM : ∀ e, 0 ≤ M e)
    (hmove : ∀ e h, M e ≤ Real.exp ((a / 24) * torusDist h e) * M h)
    (i p q : TorusSite N) :
    ∑ x, ∑ u, kernel a p x * localThree r M i x u * kernel a u q ≤
      (coerciveExpMass (r - a) ^ 2 * coerciveExpMass (r - (a / 24 + a / 8 + a / 8))) *
        (M i * kernel (a / 8) i p * kernel (a / 8) i q) := by
  let M' (e : TorusSite N) := M e * kernel r e i
  have hM' (e : TorusSite N) : 0 ≤ M' e := mul_nonneg (hM e) (kernel_nonneg _ _ _)
  have hc := contract_two_kernel ha.le ha.le (show a < r by linarith) (show a < r by linarith) M' hM' p q
  change _ ≤ (coerciveExpMass (r - a) * coerciveExpMass (r - a)) *
    ∑ e, M' e * kernel a p e * kernel a e q at hc
  change _ ≤ _
  have hs : ∑ e, M' e * kernel a p e * kernel a e q =
      ∑ e, M e * kernel r i e * kernel a e p * kernel a e q := by
    refine sum_congr rfl fun e _ => ?_
    unfold M'
    rw [kernel_comm r e i, kernel_comm a p e]
  rw [hs] at hc
  have hd := weighted_two_kernel (show 0 ≤ a / 8 by positivity) (show 0 ≤ a / 8 by positivity)
    (show a / 8 ≤ a by linarith) (show a / 8 ≤ a by linarith)
    (show 0 < r - (a / 24 + a / 8 + a / 8) by linarith) M hM hmove i p q
  have hmass := (coerciveExpMass_pos (show 0 < r - a by linarith)).le
  exact (hc.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hmass hmass))).trans_eq (by ring)

/-- Transport a moment from a column centre back to the derivative site. -/
private theorem derivative_move {a : ℝ} (ha : 0 < a)
    (i p q : TorusSite N) :
    kernel (a / 2) i p * (Real.exp ((a / 24) * torusDist i p) * kernel (a / 4) p q) ≤
      kernel (a / 8) i p * kernel (a / 8) i q := by
  unfold kernel
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (coercive_dist_triangle i p q) (show 0 ≤ a / 8 by positivity)
  have h₁ := mul_nonneg ha.le (coercive_dist_nonneg i p)
  have h₂ := mul_nonneg ha.le (coercive_dist_nonneg p q)
  linarith only [h, h₁, h₂]

/-- The product rule term with the derivative on the first transfer. -/
public theorem first_derivative_kernel {a r : ℝ} (ha : 0 < a) (hr : 2 * a < r)
    (M : TorusSite N → ℝ) (hM : ∀ e, 0 ≤ M e)
    (hmove : ∀ e h, M e ≤ Real.exp ((a / 24) * torusDist h e) * M h)
    (i p q : TorusSite N) :
    kernel (a / 2) i p *
      (∑ x, ∑ u, kernel (a / 2) p x * localTwo r M x u * kernel a u q) ≤
      (coerciveExpMass (r - a / 2) * coerciveExpMass (r - a) *
        coerciveExpMass (a / 2 - (a / 24 + a / 4))) *
          (M i * kernel (a / 8) i p * kernel (a / 8) i q) := by
  let A := coerciveExpMass (r - a / 2) * coerciveExpMass (r - a)
  let B := coerciveExpMass (a / 2 - (a / 24 + a / 4))
  have hA : 0 ≤ A := mul_nonneg
    (coerciveExpMass_pos (show 0 < r - a / 2 by linarith)).le
    (coerciveExpMass_pos (show 0 < r - a by linarith)).le
  have hB : 0 ≤ B := (coerciveExpMass_pos (show 0 < a / 2 - (a / 24 + a / 4) by linarith)).le
  have hc := contract_two_kernel (show 0 ≤ a / 2 by positivity) ha.le
    (show a / 2 < r by linarith) (show a < r by linarith) M hM p q
  have hd := weighted_one_kernel (show 0 ≤ a / 4 by positivity) (show a / 4 ≤ a by linarith)
    (show 0 < a / 2 - (a / 24 + a / 4) by linarith) M hM hmove p q
  have hm := derivative_move ha i p q
  calc
    _ ≤ kernel (a / 2) i p * (A * (B * (M p * kernel (a / 4) p q))) :=
      mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hd hA)) (kernel_nonneg _ _ _)
    _ = (A * B) * (M p * (kernel (a / 2) i p * kernel (a / 4) p q)) := by ring
    _ ≤ (A * B) * (M i * (kernel (a / 2) i p *
          (Real.exp ((a / 24) * torusDist i p) * kernel (a / 4) p q))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hB)
      refine (mul_le_mul_of_nonneg_right (hmove p i)
        (mul_nonneg (kernel_nonneg _ _ _) (kernel_nonneg _ _ _))).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [mul_assoc (M i)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hm (hM i)).trans_eq (by ring)) (mul_nonneg hA hB)

end Phi44.Proofs.Fresh
