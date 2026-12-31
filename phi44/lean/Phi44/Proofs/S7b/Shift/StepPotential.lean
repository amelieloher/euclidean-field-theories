module

public import Phi44.Defs.S7b.ConditionalLaw
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The Hessian of the conditional potential used in paper lines 1588 and 1592. -/

public section

open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

private noncomputable def shift_row (T : Matrix (TorusSite n) (TorusSite (b * n)) ℝ)
    (y : TorusSite n) : TorusField (b * n) →L[ℝ] ℝ :=
  ∑ x, T y x • ContinuousLinearMap.proj x

private theorem shift_row_apply (T : Matrix (TorusSite n) (TorusSite (b * n)) ℝ)
    (y : TorusSite n) (φ : TorusField (b * n)) :
    shift_row T y φ = (T *ᵥ φ) y := by
  simp only [shift_row, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.mulVec, dotProduct]

private theorem shift_row_single (T : Matrix (TorusSite n) (TorusSite (b * n)) ℝ)
    (y : TorusSite n) (x : TorusSite (b * n)) :
    shift_row T y (Pi.single x 1) = T y x := by
  rw [shift_row_apply, Matrix.mulVec_single_one]
  rfl

private theorem shift_partial_add {H G : TorusField (b * n) → ℝ}
    (hH : Differentiable ℝ H) (hG : Differentiable ℝ G) (x : TorusSite (b * n)) :
    sitePartial x (fun φ => H φ + G φ) = fun φ => sitePartial x H φ + sitePartial x G φ := by
  funext φ
  change fderiv ℝ (H + G) φ (Pi.single x 1) = _
  rw [fderiv_add (hH φ) (hG φ)]
  rfl

private theorem shift_partial_differentiable {H : TorusField (b * n) → ℝ}
    (hH : ContDiff ℝ 2 H) (x : TorusSite (b * n)) : Differentiable ℝ (sitePartial x H) :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single x 1 : TorusField (b * n))).differentiable.comp
    ((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))

/-- The extra Hessian in the conditional expectation is the Gram matrix of
the block map, independently of the external field. -/
theorem shift_conditional_secondPartial {H : TorusField (b * n) → ℝ}
    (hH : ContDiff ℝ 2 H) (p : TorusField n)
    (φ : TorusField (b * n)) (x j : TorusSite (b * n)) :
    sitePartial x (sitePartial j (conditionalPotential b H p)) φ =
      sitePartial x (sitePartial j H) φ + ((blockAvg b n)ᵀ * blockAvg b n) x j := by
  let T := blockAvg b n
  let L := shift_row T
  let G := fun ψ : TorusField (b * n) => 1 / 2 * ∑ y, (L y ψ - p y) ^ 2
  have heq : conditionalPotential b H p = fun ψ => H ψ + G ψ := by
    funext ψ
    simp only [conditionalPotential, G, L, shift_row_apply, T]
  have hL (y : TorusSite n) : ContDiff ℝ ∞ fun ψ => L y ψ - p y :=
    (L y).contDiff.sub contDiff_const
  have hG : ContDiff ℝ ∞ G := by
    unfold G
    exact contDiff_const.mul (ContDiff.sum fun y _ => (hL y).pow 2)
  have hp (ψ : TorusField (b * n)) :
      HasFDerivAt G (∑ y, (L y ψ - p y) • L y) ψ := by
    have hterm (y : TorusSite n) :
        HasFDerivAt (fun ψ => 1 / 2 * (L y ψ - p y) ^ 2) ((L y ψ - p y) • L y) ψ := by
      convert (((L y).hasFDerivAt.sub_const (p y)).pow 2).const_mul (1 / 2 : ℝ) using 1
      ext δ
      simp only [smul_apply, smul_eq_mul]
      ring
    simpa only [G, Finset.mul_sum] using
      HasFDerivAt.fun_sum (fun y (_ : y ∈ (Finset.univ : Finset (TorusSite n))) => hterm y)
  have hpartial : sitePartial j G = fun ψ => ∑ y, (L y ψ - p y) * T y j := by
    funext ψ
    rw [sitePartial, (hp ψ).fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul,
      L, shift_row_single]
  have hpartial₂ :
      sitePartial x (sitePartial j G) φ = ∑ y, T y x * T y j := by
    have hder := HasFDerivAt.fun_sum (fun y (_ : y ∈ (Finset.univ : Finset (TorusSite n))) =>
      ((L y).hasFDerivAt (x := φ)).sub_const (p y) |>.mul_const (T y j))
    rw [hpartial, sitePartial, hder.fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul,
      L, shift_row_single]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  rw [heq, shift_partial_add (hH.differentiable (by norm_num))
      (hG.differentiable (by simp)) j,
    shift_partial_add (shift_partial_differentiable hH j)
      (shift_partial_differentiable (hG.of_le (by simp)) j) x]
  change sitePartial x (sitePartial j H) φ + sitePartial x (sitePartial j G) φ = _
  rw [hpartial₂]
  rfl

end Phi44.Proofs
