module

public import Phi44.Defs.S7b.ModeShift
public import Phi44.Proofs.S7b.Shift.Kernel
import Phi44.Proofs.S7b.Shift.Derivatives
import Phi44.Proofs.S7b.Mode.Energy
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Shift.StepPotential

/-! Identification and localization of the Hessian difference at the shifted
conditional law (paper line 1592). -/

public section

open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

private theorem shift_partial_translate {X : Type*} [Fintype X] [DecidableEq X]
    (q : X → ℝ) (c : ℝ) (F : (X → ℝ) → ℝ) (i : X) :
    sitePartial i (fun z => F (q + z) + c) = fun z => sitePartial i F (q + z) := by
  funext z
  rw [sitePartial, fderiv_add_const, fderiv_comp_add_left]
  rfl

private theorem shift_second_translate {X : Type*} [Fintype X] [DecidableEq X]
    (q : X → ℝ) (c : ℝ) (F : (X → ℝ) → ℝ) (i j : X) (z : X → ℝ) :
    sitePartial i (sitePartial j (fun z => F (q + z) + c)) z =
      sitePartial i (sitePartial j F) (q + z) := by
  rw [shift_partial_translate]
  simpa only [add_zero] using congrFun (shift_partial_translate q 0 (sitePartial j F) i) z

/-- After translation, the conditional Hessian is the fine Hessian at the
translated field plus the block Gram matrix. -/
theorem shift_mode_hessian {H : TorusField (b * n) → ℝ} (hH : ContDiff ℝ 2 H)
    {p : TorusField n} {q : TorusField (b * n)} (hq : IsMode b H p q)
    (z' : TorusField n) (z : TorusField (b * n)) (i j : TorusSite (b * n)) :
    sitePartial i (sitePartial j (conditionalPotential b (shiftedEnergy H q 1 1) z')) z =
      hessian H (q + z) i j + ((blockAvg b n)ᵀ * blockAvg b n) i j := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ ψ, conditionalPotential b H (p + z') (q + ψ) =
      conditionalPotential b (shiftedEnergy H q 1 1) z' ψ + c :=
    ⟨_, modeShift_potential_plus (hH.differentiable (by norm_num)) hq z'⟩
  have he : conditionalPotential b (shiftedEnergy H q 1 1) z' =
      fun ψ => conditionalPotential b H (p + z') (q + ψ) + (-c) := by
    funext ψ
    rw [hc, add_neg_cancel_right]
  rw [he, shift_second_translate, shift_conditional_secondPartial hH, gibbs_secondPartial hH,
    hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply]
  rfl

/-- The version of the Hessian difference envelope used in the datum
estimate for the transfer fluctuation. -/
theorem shift_mode_hessian_difference {H : TorusField (b * n) → ℝ} (hH : ContDiff ℝ ∞ H)
    {p : TorusField n} {q : TorusField (b * n)} (hq : IsMode b H p q)
    {s ε : ℝ} (hthird : ∀ φ xs, |derivEntry 3 H φ xs| ≤ ε * env s 1 xs)
    (z' : TorusField n) :
    let W := conditionalPotential b (shiftedEnergy H q 1 1) z'
    ∀ z i j, |sitePartial i (sitePartial j W) 0 - sitePartial i (sitePartial j W) z| ≤
      ε * ∑ k, |z k| * ∑ a, shiftKernel s a k * shiftKernel s a i * shiftKernel s a j := by
  dsimp only
  intro z i j
  have hH₂ : ContDiff ℝ 2 H := hH.of_le (by simp)
  rw [shift_mode_hessian hH₂ hq, shift_mode_hessian hH₂ hq, add_zero, add_sub_add_right_eq_sub]
  apply (shift_hessian_difference hH hthird q z i j).trans_eq
  unfold env shiftKernel
  simp only [Pi.one_apply, one_mul, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, mul_add, Real.exp_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by
    have he : Matrix.vecHead (Matrix.vecTail ![i, j]) = j := rfl
    rw [he]
    ring

/-- The deterministic column solves the Hessian equation at the shifted origin. -/
theorem shift_mode_column {H : TorusField (b * n) → ℝ} (hH : ContDiff ℝ 2 H)
    {p : TorusField n} {q : TorusField (b * n)} (hq : IsMode b H p q)
    (z' : TorusField n)
    (hv : IsUnit (hessian H 0 + (blockAvg b n)ᵀ * blockAvg b n +
      (hessian H q - hessian H 0)).det) (i : TorusSite (b * n)) (y : TorusSite n) :
    let W := conditionalPotential b (shiftedEnergy H q 1 1) z'
    ∑ j, sitePartial i (sitePartial j W) 0 *
      columnMatrix b (hessian H 0) (hessian H q - hessian H 0) j y = (blockAvg b n)ᵀ i y := by
  dsimp only
  let A := hessian H 0 + (blockAvg b n)ᵀ * blockAvg b n + (hessian H q - hessian H 0)
  have he : A = hessian H q + (blockAvg b n)ᵀ * blockAvg b n := by unfold A; abel
  simp only [shift_mode_hessian hH hq, add_zero]
  change ((hessian H q + (blockAvg b n)ᵀ * blockAvg b n) *
    columnMatrix b (hessian H 0) (hessian H q - hessian H 0)) i y = _
  rw [← he]
  unfold columnMatrix
  change (A * (A⁻¹ * (blockAvg b n)ᵀ)) i y = _
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hv]

end Phi44.Proofs
