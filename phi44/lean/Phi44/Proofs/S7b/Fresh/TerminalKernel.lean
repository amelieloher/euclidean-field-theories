module

public import Phi44.Proofs.S7b.Fresh.LocalKernel
import Phi44.Proofs.S7b.Fresh.ContractKernel
import Mathlib.Tactic.Linarith

/-!
# Terminal kernels of the fresh difference

Once one local factor carries the mode weight, all remaining factors
are summed around its centre. Both the covariance and the column
response retain the two coarse locations at rate `a/24`.
-/

open Finset

namespace Phi44.Proofs.Fresh

variable {N : ℕ} [NeZero N]

/-- Sum the covariance kernel with the centre of its weighted factor
held fixed. -/
public theorem covariance_terminal {a r : ℝ} (ha : 0 < a) (hr : 2 * a < r)
    (M W : TorusSite N → ℝ) (hM : ∀ i, 0 ≤ M i) (hW : ∀ i, 0 ≤ W i)
    (hmove : ∀ e h, M e ≤ Real.exp ((a / 24) * torusDist h e) * M h)
    (p q : TorusSite N) :
    ∑ x, ∑ i, localOne r W x * kernel a x i *
        (M i * kernel (a / 8) i p * kernel (a / 8) i q) ≤
      (coerciveExpMass (r - a) * coerciveExpMass (a - (a / 24 + a / 24 + a / 24))) *
        localTwo (a / 24) (fun h => W h * M h) p q := by
  let R := coerciveExpMass (r - a)
  let S := coerciveExpMass (a - (a / 24 + a / 24 + a / 24))
  let G (i : TorusSite N) := M i * kernel (a / 8) i p * kernel (a / 8) i q
  have hG (i : TorusSite N) : 0 ≤ G i :=
    mul_nonneg (mul_nonneg (hM i) (kernel_nonneg _ _ _)) (kernel_nonneg _ _ _)
  have hR : 0 ≤ R := (coerciveExpMass_pos (show 0 < r - a by linarith)).le
  have hc (h i : TorusSite N) := kernel_convolve ha.le (show a < r by linarith) h i
  have hd (h : TorusSite N) := weighted_two_kernel
    (show 0 ≤ a / 24 by positivity) (show 0 ≤ a / 24 by positivity)
    (show a / 24 ≤ a / 8 by linarith) (show a / 24 ≤ a / 8 by linarith)
    (show 0 < a - (a / 24 + a / 24 + a / 24) by linarith) M hM hmove h p q
  change ∑ x, ∑ i, localOne r W x * kernel a x i * G i ≤ (R * S) * _
  calc
    _ = ∑ h, W h * (∑ i, (∑ x, kernel r h x * kernel a x i) * G i) := by
      unfold localOne
      simp only [mul_sum, sum_mul]
      let F (h x i : TorusSite N) := W h * kernel r h x * kernel a x i * G i
      change ∑ x, ∑ i, ∑ h, F h x i = _
      calc
        _ = ∑ x, ∑ h, ∑ i, F h x i := sum_congr rfl fun _ _ => sum_comm
        _ = ∑ h, ∑ x, ∑ i, F h x i := sum_comm
        _ = ∑ h, ∑ i, ∑ x, F h x i := sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_congr rfl fun h _ => sum_congr rfl fun i _ => sum_congr rfl fun x _ => by unfold F; ring
    _ ≤ ∑ h, W h * (R * (S * (M h * kernel (a / 24) h p * kernel (a / 24) h q))) := by
      refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (hW h)
      have hi : ∑ i, (∑ x, kernel r h x * kernel a x i) * G i ≤ ∑ i, (R * kernel a h i) * G i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc h i) (hG i)
      refine hi.trans ?_
      conv_lhs => simp only [mul_assoc, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hR
      simpa only [G, mul_assoc, mul_comm, mul_left_comm] using hd h
    _ = _ := by
      unfold localTwo
      rw [mul_sum]
      exact sum_congr rfl fun h _ => by ring

/-- Sum the first column response against the form and the other column. -/
public theorem response_terminal {a r : ℝ} (ha : 0 < a) (hr : 2 * a < r)
    (M W : TorusSite N → ℝ) (hM : ∀ i, 0 ≤ M i) (hW : ∀ i, 0 ≤ W i)
    (hmove : ∀ e h, M e ≤ Real.exp ((a / 24) * torusDist h e) * M h)
    (p q : TorusSite N) :
    ∑ x, ∑ u, localTwo (a / 4) W x p * localTwo r M x u * kernel a u q ≤
      (coerciveExpMass (r - a / 4) * coerciveExpMass (r - a) *
        coerciveExpMass (a / 4 - (a / 24 + a / 24))) *
        localTwo (a / 24) (fun h => W h * M h) p q := by
  let R := coerciveExpMass (r - a / 4) * coerciveExpMass (r - a)
  let S := coerciveExpMass (a / 4 - (a / 24 + a / 24))
  have hR : 0 ≤ R := mul_nonneg
    (coerciveExpMass_pos (show 0 < r - a / 4 by linarith)).le
    (coerciveExpMass_pos (show 0 < r - a by linarith)).le
  have hS : 0 ≤ S := (coerciveExpMass_pos (show 0 < a / 4 - (a / 24 + a / 24) by linarith)).le
  have hK (h : TorusSite N) : ∑ x, ∑ u, kernel (a / 4) h x * localTwo r M x u * kernel a u q ≤
      R * ∑ e, M e * kernel (a / 4) h e * kernel a e q :=
    contract_two_kernel (by positivity) ha.le (by linarith) (by linarith) M hM h q
  have hK' (h : TorusSite N) := weighted_one_kernel (show 0 ≤ a / 24 by positivity)
    (show a / 24 ≤ a by linarith) (show 0 < a / 4 - (a / 24 + a / 24) by linarith) M hM hmove h q
  calc
    _ = ∑ h, (W h * kernel (a / 4) h p) *
      (∑ x, ∑ u, kernel (a / 4) h x * localTwo r M x u * kernel a u q) := by
      have he (x : TorusSite N) : localTwo (a / 4) W x p =
          ∑ i, W i * kernel (a / 4) i x * kernel (a / 4) i p := rfl
      simp only [he, sum_mul, mul_sum]
      let F (h x u : TorusSite N) :=
        W h * kernel (a / 4) h x * kernel (a / 4) h p * localTwo r M x u * kernel a u q
      change ∑ x, ∑ u, ∑ h, F h x u = _
      calc
        _ = ∑ x, ∑ h, ∑ u, F h x u := sum_congr rfl fun _ _ => sum_comm
        _ = ∑ h, ∑ x, ∑ u, F h x u := sum_comm
        _ = _ := sum_congr rfl fun h _ => sum_congr rfl fun x _ => sum_congr rfl fun u _ => by unfold F; ring
    _ ≤ ∑ h, (W h * kernel (a / 24) h p) * (R * (S * (M h * kernel (a / 24) h q))) := by
      refine sum_le_sum fun h _ => ?_
      have hn : 0 ≤ ∑ x, ∑ u, kernel (a / 4) h x * localTwo r M x u * kernel a u q :=
        sum_nonneg fun x _ => sum_nonneg fun u _ => mul_nonneg
          (mul_nonneg (kernel_nonneg _ _ _) (localTwo_nonneg r hM _ _)) (kernel_nonneg _ _ _)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (kernel_anti (show a / 24 ≤ a / 4 by linarith) _ _) (hW h))
        ((hK h).trans (mul_le_mul_of_nonneg_left (hK' h) hR)) hn
        (mul_nonneg (hW h) (kernel_nonneg _ _ _))
    _ = _ := by
      unfold localTwo
      rw [mul_sum]
      exact sum_congr rfl fun h _ => by unfold R S; ring

end Phi44.Proofs.Fresh
