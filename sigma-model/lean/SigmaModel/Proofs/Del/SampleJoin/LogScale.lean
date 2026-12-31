module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Length of the profile shrink for DelSampleJoin

A derivative bounded by the reciprocal scale gives a Lipschitz path in log scale,
P2:L4511–4514.
-/

public section

namespace SigmaModel.DelSampleJoin

/-- Reparametrize a positive-scale family with logarithmic time. -/
theorem norm_sub_le_log_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s t C : ℝ}
    (hf : ∀ u > 0, DifferentiableAt ℝ f u)
    (hbound : ∀ u > 0, ‖deriv f u‖ ≤ C / u) :
    ‖f (Real.exp s) - f (Real.exp t)‖ ≤ C * |s - t| := by
  let F := f ∘ Real.exp
  have hdiff (x : ℝ) : DifferentiableAt ℝ F x :=
    (hf _ (Real.exp_pos _)).comp x (Real.differentiable_exp x)
  have hder (x : ℝ) : ‖deriv F x‖ ≤ C := by
    change ‖deriv (f ∘ Real.exp) x‖ ≤ C
    rw [((hf _ (Real.exp_pos x)).hasDerivAt.scomp x (Real.hasDerivAt_exp x)).deriv,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (hbound _ (Real.exp_pos _)) (Real.exp_pos _).le).trans_eq
      (by rw [← mul_div_assoc, mul_comm (Real.exp x), mul_div_cancel_right₀ _ (Real.exp_ne_zero _)])
  change ‖F s - F t‖ ≤ C * |s - t|
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff x) (fun x _ => hder x)
      (Set.mem_univ t) (Set.mem_univ s)

theorem profile_log_length_le {L r s : ℝ} (hL : 1 ≤ L) (hr : 0 < r) (hs : 0 < s)
    (k : ℕ) :
    |Real.log (r / L ^ (-(k : ℤ))) - Real.log s| ≤
      (|Real.log (r / s)| + Real.log L) * (1 + k) := by
  have hL₀ : 0 < L := by linarith
  rw [Real.log_div hr.ne' (zpow_ne_zero _ hL₀.ne'), Real.log_zpow, Int.cast_neg,
    Int.cast_natCast]
  rw [show Real.log r - -(k : ℝ) * Real.log L - Real.log s =
    Real.log (r / s) + k * Real.log L by rw [Real.log_div hr.ne' hs.ne']; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL))]
  nlinarith [mul_nonneg (abs_nonneg (Real.log (r / s))) (Nat.cast_nonneg (α := ℝ) k),
    Real.log_nonneg hL]

end SigmaModel.DelSampleJoin

