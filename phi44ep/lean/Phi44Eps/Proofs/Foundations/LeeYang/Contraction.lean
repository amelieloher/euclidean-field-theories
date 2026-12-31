module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contraction in the bidisk, for the theorem of Lee and Yang

Background F7 (`Phi44Eps.LeeYangZeros.Stmt`; paper `paper/phi44eps.tex`, line 831).

* `asano_contraction_ne_zero`: if `a + bz + cw + dzw` has no zero in the open bidisk, then `a + du ≠ 0` for `|u| < 1` (Asano).
* `add_ferromagnetic_bond_ne_zero`: a ferromagnetic bond multiplies the coefficients `b` and `c` by `t ∈ [0,1]`, and this keeps the property.

Ported from the formalization of the four-dimensional model, `archive/v1/Phi44/LeeYang/Contraction.lean`.
-/

public section

namespace Phi44Eps.Proofs.LeeYang

open Metric Set

private theorem norm_le_of_affine_ne_zero {a b : ℂ}
    (h : ∀ z : ℂ, ‖z‖ < 1 → a + b * z ≠ 0) : ‖b‖ ≤ ‖a‖ := by
  by_contra! hlt
  have hb : b ≠ 0 := by
    intro hb
    simp [hb, not_lt.mpr (norm_nonneg a)] at hlt
  apply h (-a / b)
  · rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hb)]
    exact hlt
  · rw [mul_div_cancel₀ _ hb, add_neg_cancel]

private theorem boundary_coefficients {a b c d : ℂ}
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → a + b * z + (c + d * z) * w ≠ 0) :
    ‖c‖ ^ 2 + ‖d‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hclosed : IsClosed {z : ℂ | ‖c + d * z‖ ≤ ‖a + b * z‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hball : ball (0 : ℂ) 1 ⊆ {z : ℂ | ‖c + d * z‖ ≤ ‖a + b * z‖} := by
    intro z hz
    exact norm_le_of_affine_ne_zero (h z · (by simpa only [mem_ball, dist_zero_right] using hz))
  have hall := hclosed.closure_subset_iff.mpr hball
  rw [closure_ball 0 one_ne_zero] at hall
  have hp : ‖c + d‖ ≤ ‖a + b‖ := by simpa using hall (show (1 : ℂ) ∈ closedBall 0 1 by simp)
  have hm : ‖c - d‖ ≤ ‖a - b‖ := by
    simpa [sub_eq_add_neg] using hall (show (-1 : ℂ) ∈ closedBall 0 1 by simp)
  have hp' := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hm' := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ)] at hp'
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)] at hm'
  linarith only [hp', hm']

/-- The contraction `A + Bz + Cw + Dzw ↦ A + Dz'` preserves nonvanishing in the bidisk. -/
theorem asano_contraction_ne_zero {a b c d : ℂ}
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → a + b * z + (c + d * z) * w ≠ 0)
    {u : ℂ} (hu : ‖u‖ < 1) : a + d * u ≠ 0 := by
  have ha : a ≠ 0 := by simpa using h 0 0 (by simp) (by simp)
  have hswap (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
      a + c * z + (b + d * z) * w ≠ 0 := by
    convert h w z hw hz using 1
    ring
  have h₁ := boundary_coefficients h
  have h₂ := boundary_coefficients hswap
  have hd : ‖d‖ ≤ ‖a‖ := by
    nlinarith only [h₁, h₂, norm_nonneg d, norm_nonneg a]
  intro heq
  have he : ‖a‖ = ‖d‖ * ‖u‖ := by
    rw [← norm_mul, eq_neg_of_add_eq_zero_left heq, norm_neg]
  exact ((mul_le_mul_of_nonneg_right hd (norm_nonneg u)).trans_lt
    (mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) hu)).ne' he

private theorem bond_ne_zero {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 + (t : ℂ) * z + ((t : ℂ) + z) * w ≠ 0 := by
  have hs : ‖(t : ℂ) + z‖ ≤ ‖1 + (t : ℂ) * z‖ := by
    have hz' : Complex.normSq z ≤ 1 := by
      rw [← Complex.sq_norm]
      nlinarith only [hz, norm_nonneg z]
    have hts : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht₀, ht₁]
    have hid : Complex.normSq (1 + (t : ℂ) * z) - Complex.normSq ((t : ℂ) + z) =
        (1 - t ^ 2) * (1 - Complex.normSq z) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [← Complex.sq_norm, ← Complex.sq_norm] at hid
    nlinarith only [hid, mul_nonneg hts (sub_nonneg.mpr hz'),
      norm_nonneg ((t : ℂ) + z), norm_nonneg (1 + (t : ℂ) * z)]
  have ha : 1 + (t : ℂ) * z ≠ 0 := by
    intro h
    have he : ‖(t : ℂ) * z‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀] at he
    exact ((mul_le_mul_of_nonneg_right ht₁ (norm_nonneg z)).trans_lt
      (by simpa only [one_mul] using hz)).ne he
  intro h
  have he : ‖1 + (t : ℂ) * z‖ = ‖(t : ℂ) + z‖ * ‖w‖ := by
    rw [← norm_mul, eq_neg_of_add_eq_zero_left h, norm_neg]
  exact ((mul_le_mul_of_nonneg_right hs (norm_nonneg w)).trans_lt
    (mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) hw)).ne' he

private theorem first_bond_contraction {a b c d : ℂ} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → a + b * z + (c + d * z) * w ≠ 0)
    {z w v : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hv : ‖v‖ < 1) :
    (a + c * w) * (1 + t * v) + (b + d * w) * (t + v) * z ≠ 0 := by
  refine asano_contraction_ne_zero (b := (b + d * w) * (1 + t * v))
    (c := (a + c * w) * (t + v)) (fun x y hx hy => ?_) hz
  convert mul_ne_zero (h x w hx hw) (bond_ne_zero ht₀ ht₁ hv hy) using 1
  ring

/-- Adding a ferromagnetic bond multiplies the two disagreeing-spin
coefficients by `t = exp (-2J)`. This operation is two contractions against
the polynomial of one bond. -/
theorem add_ferromagnetic_bond_ne_zero {a b c d : ℂ} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → a + b * z + (c + d * z) * w ≠ 0)
    {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    a + ((t : ℂ) * b) * z + ((t : ℂ) * c + d * z) * w ≠ 0 := by
  refine asano_contraction_ne_zero (b := c + t * d * z) (c := t * a + b * z)
    (fun x y hx hy => ?_) hw
  convert first_bond_contraction ht₀ ht₁ h hz hx hy using 1
  ring

end Phi44Eps.Proofs.LeeYang
