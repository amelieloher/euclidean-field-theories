module

public import Phi44Eps.Proofs.S10.Calculus.Tests
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The derivatives of the waves

Paper `paper/phi44eps.tex`, lines 5209–5225. The derivatives of order at most two of `cos⟨k,z⟩ - 1`, `sin⟨k,z⟩` and `cos⟨k,z⟩` are at most `|k|²(1+|z|)²`, `|k|(1+|k|)(1+|z|)` and `(1+|k|)²`.
-/

public section

namespace Phi44Eps.Proofs.SourceFlow

open KernelNorm

/-- A function of one variable along a direction. -/
private theorem hasJet_line {f f₁ f₂ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h1 : deriv f = f₁) (h2 : deriv f₁ = f₂) (k z : Space) {A : ℝ} (a0 : |f (inner ℝ k z)| ≤ A) (a1 : |f₁ (inner ℝ k z)| * ‖k‖ ≤ A) (a2 : |f₂ (inner ℝ k z)| * ‖k‖ ^ 2 ≤ A) :
    HasJet A (fun y => f (inner ℝ k y)) z := by
  intro i hi
  have e : (fun y : Space => f (inner ℝ k y)) = f ∘ (innerSL ℝ k) := rfl
  have hi' : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf _ hi']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, innerSL_apply_norm, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  interval_cases i
  · simpa using a0
  · rw [iteratedDeriv_one, h1, pow_one]
    exact a1
  · rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]
    exact a2

private theorem inner_le (k z : Space) : |inner ℝ k z| ≤ ‖k‖ * ‖z‖ := abs_real_inner_le_norm k z

theorem hasJet_cos (k z : Space) : HasJet ((1 + ‖k‖) ^ 2) (fun y => Real.cos (inner ℝ k y)) z := by
  have hk := norm_nonneg k
  have hs := Real.abs_sin_le_one (inner ℝ k z)
  have hc := Real.abs_cos_le_one (inner ℝ k z)
  refine hasJet_line (f₁ := fun x => -Real.sin x) (f₂ := fun x => -Real.cos x) Real.contDiff_cos Real.deriv_cos' (by funext x; simp) k z ?_ ?_ ?_
  · nlinarith
  · rw [abs_neg]
    nlinarith
  · rw [abs_neg]
    nlinarith [sq_nonneg ‖k‖]

theorem hasJet_sin (k z : Space) : HasJet (‖k‖ * (1 + ‖k‖) * (1 + ‖z‖)) (fun y => Real.sin (inner ℝ k y)) z := by
  have hk := norm_nonneg k
  have hz := norm_nonneg z
  have hs := Real.abs_sin_le_one (inner ℝ k z)
  have hc := Real.abs_cos_le_one (inner ℝ k z)
  have h1 : |Real.sin (inner ℝ k z)| ≤ ‖k‖ * ‖z‖ := Real.abs_sin_le_abs.trans (inner_le k z)
  have h2 : 0 ≤ ‖k‖ * ‖z‖ := by positivity
  have h3 : 0 ≤ ‖k‖ * ‖k‖ := by positivity
  have h4 : 0 ≤ ‖k‖ * ‖k‖ * ‖z‖ := by positivity
  have e : ‖k‖ * (1 + ‖k‖) * (1 + ‖z‖) = ‖k‖ + ‖k‖ * ‖z‖ + ‖k‖ * ‖k‖ + ‖k‖ * ‖k‖ * ‖z‖ := by ring
  refine hasJet_line (f₁ := Real.cos) (f₂ := fun x => -Real.sin x) Real.contDiff_sin Real.deriv_sin Real.deriv_cos' k z ?_ ?_ ?_ <;> rw [e]
  · linarith
  · linarith [mul_le_of_le_one_left hk hc]
  · rw [abs_neg, pow_two]
    linarith [mul_le_of_le_one_left h3 hs]

theorem hasJet_cos_sub_one (k z : Space) : HasJet (‖k‖ ^ 2 * (1 + ‖z‖) ^ 2) (fun y => Real.cos (inner ℝ k y) - 1) z := by
  have hk := norm_nonneg k
  have hz := norm_nonneg z
  have hc := Real.abs_cos_le_one (inner ℝ k z)
  have h1 : |Real.sin (inner ℝ k z)| ≤ ‖k‖ * ‖z‖ := Real.abs_sin_le_abs.trans (inner_le k z)
  have h2 : 0 ≤ ‖k‖ ^ 2 * ‖z‖ := by positivity
  have h3 : 0 ≤ ‖k‖ ^ 2 * ‖z‖ ^ 2 := by positivity
  have h4 : 0 ≤ ‖k‖ ^ 2 := by positivity
  have e : ‖k‖ ^ 2 * (1 + ‖z‖) ^ 2 = ‖k‖ ^ 2 + 2 * (‖k‖ ^ 2 * ‖z‖) + ‖k‖ ^ 2 * ‖z‖ ^ 2 := by ring
  refine hasJet_line (f := fun x => Real.cos x - 1) (f₁ := fun x => -Real.sin x) (f₂ := fun x => -Real.cos x) (Real.contDiff_cos.sub contDiff_const) (by funext x; simp) (by funext x; simp) k z ?_ ?_ ?_ <;> rw [e]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one _))]
    have h5 := Real.one_sub_sq_div_two_le_cos (x := inner ℝ k z)
    have h6 : (inner ℝ k z : ℝ) ^ 2 ≤ ‖k‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (inner_le k z) 2
    linarith
  · rw [abs_neg]
    calc _ ≤ ‖k‖ * ‖z‖ * ‖k‖ := mul_le_mul_of_nonneg_right h1 hk
      _ = ‖k‖ ^ 2 * ‖z‖ := by ring
      _ ≤ _ := by linarith
  · rw [abs_neg]
    linarith [mul_le_of_le_one_left h4 hc]

theorem contDiff_wave (k : Space) : ContDiff ℝ 2 (fun y : Space => Real.cos (inner ℝ k y)) ∧ ContDiff ℝ 2 (fun y : Space => Real.sin (inner ℝ k y)) :=
  ⟨Real.contDiff_cos.comp (contDiff_const.inner ℝ contDiff_id), Real.contDiff_sin.comp (contDiff_const.inner ℝ contDiff_id)⟩

end Phi44Eps.Proofs.SourceFlow
