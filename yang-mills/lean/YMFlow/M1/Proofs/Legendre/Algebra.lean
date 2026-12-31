module

public import YMFlow.M1.Proofs.Legendre.Entry
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace YMFlow.M1.Legendre

open YMFlow

theorem vecMul_pi (h : Dir → ℂ) : star h ᵥ* piOf h = 0 := by
  rw [piOf, vecMul_sub, vecMul_proj]
  simp

theorem star_pi_perp (h u : Dir → ℂ) : star h ⬝ᵥ (piOf h *ᵥ u) = 0 := by
  rw [dotProduct_mulVec, vecMul_pi]
  simp

/-- The symbol is nonnegative. -/
theorem Y_re_nonneg {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hH : Y.IsHermitian) (hY : Y *ᵥ h = 0)
    (hc : ∀ w : Dir → ℂ, star h ⬝ᵥ w = 0 →
      lam * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (Y *ᵥ w)).re) (u : Dir → ℂ) :
    0 ≤ (star u ⬝ᵥ (Y *ᵥ u)).re := by
  have h1 := congr_form Y (piOf h) u
  rw [(piOf_herm h).eq] at h1
  have h2 : piOf h * Y * piOf h = Y := by rw [Lib.Misc.pi_mul_Y hH hY, Lib.Misc.Y_mul_pi hY]
  rw [h2] at h1
  rw [← h1]
  refine le_trans ?_ (hc _ (star_pi_perp h u))
  refine mul_nonneg hlam ?_
  exact (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (piOf h *ᵥ u))).1

/-- The variational identity at one frequency. -/
theorem var_identity {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hh : h ≠ 0) (hH : Y.IsHermitian) (hY : Y *ᵥ h = 0)
    (hc : ∀ w : Dir → ℂ, star h ⬝ᵥ w = 0 →
      lam * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (Y *ᵥ w)).re) (x u : Dir → ℂ)
    (hx : star h ⬝ᵥ x = 0) :
    2 * (star x ⬝ᵥ u).re - (star u ⬝ᵥ (Y *ᵥ u)).re =
      (star x ⬝ᵥ (transInvMat Y h *ᵥ x)).re -
        (star (u - transInvMat Y h *ᵥ x) ⬝ᵥ (Y *ᵥ (u - transInvMat Y h *ᵥ x))).re := by
  set v := transInvMat Y h *ᵥ x with hv
  have hYv : Y *ᵥ v = x := by
    rw [hv, mulVec_mulVec, Y_mul_C hlam hh hH hY hc, Lib.Misc.pi_mulVec_perp hx]
  have h1 := Lib.Misc.form_expand Y u v 1
  rw [one_smul, mul_one, star_one, one_mul, one_mul, hYv, Lib.Misc.herm_swap hH u v, hYv] at h1
  have h3 : (star v ⬝ᵥ x).re = (star x ⬝ᵥ v).re := Lib.Misc.re_swap _ _
  have e1 := congrArg Complex.re h1
  simp only [Complex.sub_re, Complex.add_re, Complex.star_def, Complex.conj_re] at e1
  rw [one_mul, h3] at e1
  rw [e1, Lib.Misc.re_swap u x]
  ring

end YMFlow.M1.Legendre
