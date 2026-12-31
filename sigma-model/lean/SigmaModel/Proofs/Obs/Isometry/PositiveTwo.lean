module

public import SigmaModel.Proofs.Bg.Kernels.Resolvent.Coercive
public import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Coercivity of invertible Hermitian two-dimensional symbols (L996–L1000).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg Bg.Resolvent
open scoped Matrix

theorem positive_of_continuous_ne_zero {X : Type} [TopologicalSpace X]
    [PreconnectedSpace X] {f : X → ℝ} (hf : Continuous f)
    (hn : ∀ x, f x ≠ 0) (x₀ : X) (h₀ : 0 < f x₀) (x : X) :
    0 < f x := by
  by_contra! h
  have he : (0 : ℝ) ∈ Set.Icc (f x) (f x₀) := ⟨h, h₀.le⟩
  obtain ⟨y, _, hy⟩ := isPreconnected_univ.intermediate_value
    (Set.mem_univ x) (Set.mem_univ x₀) hf.continuousOn he
  exact hn y hy

private theorem hermitian_entries {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.IsHermitian) :
    (A 0 0).im = 0 ∧ (A 1 1).im = 0 ∧ A 1 0 = star (A 0 1) := by
  have h₀ := congrFun (congrFun h.eq 0) 0
  have h₁ := congrFun (congrFun h.eq 1) 1
  have h₂ := congrFun (congrFun h.eq 1) 0
  simp only [Matrix.conjTranspose_apply] at h₀ h₁ h₂
  have hi₀ := congrArg Complex.im h₀
  have hi₁ := congrArg Complex.im h₁
  simp only [Complex.star_def, Complex.conj_im] at hi₀ hi₁
  exact ⟨by linarith, by linarith, h₂.symm⟩

theorem hermitian_det_real {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.IsHermitian) :
    (A.det).im = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := hermitian_entries h
  simp [Matrix.det_fin_two, h₀, h₁, h₂, Complex.mul_im,
    Complex.sub_im]
  ring

theorem hermitian_det_formula {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.IsHermitian) :
    (A.det).re = (A 0 0).re * (A 1 1).re - ‖A 0 1‖ ^ 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := hermitian_entries h
  simp only [Matrix.det_fin_two, Complex.sub_re, Complex.mul_re, h₀, h₁, h₂,
    Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Sylvester's criterion for a two-by-two Hermitian matrix, with a scalar shift. -/
theorem coercive_of_shifted_det {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : A.IsHermitian) {γ : ℝ} (ha : γ < (A 0 0).re)
    (hd : 0 ≤ (A.det).re - γ * ((A 0 0).re + (A 1 1).re) + γ ^ 2) :
    IsKernelCoercive A γ := by
  obtain ⟨h₀, h₁, h₂⟩ := hermitian_entries h
  intro v
  let a := (A 0 0).re
  let b := (A 0 1).re
  let c := (A 0 1).im
  let d := (A 1 1).re
  have he : (a - γ) * (reQuad A v - γ * sqNorm v) =
      ((a - γ) * (v 0).re + b * (v 1).re - c * (v 1).im) ^ 2 +
      ((a - γ) * (v 0).im + b * (v 1).im + c * (v 1).re) ^ 2 +
      ((a - γ) * (d - γ) - (b ^ 2 + c ^ 2)) *
        ((v 1).re ^ 2 + (v 1).im ^ 2) := by
    unfold a b c d reQuad sqNorm
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, h₀, h₁, h₂, Complex.star_def, Complex.conj_re,
      Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hdet : 0 ≤ (a - γ) * (d - γ) - (b ^ 2 + c ^ 2) := by
    rw [hermitian_det_formula h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hd
    dsimp [a, b, c, d]
    nlinarith only [hd]
  have hpos : 0 ≤ (a - γ) * (reQuad A v - γ * sqNorm v) := by
    rw [he]
    positivity
  have hr := (mul_nonneg_iff_of_pos_left (sub_pos.mpr ha)).mp hpos
  exact sub_nonneg.mp hr

/-- An invertible Hermitian symbol which starts at the identity has uniformly
positive real-frequency matrices, if both it and its inverse have bounded entries. -/
theorem coercive_of_bounded_inverse {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (A J : X → Matrix (Fin 2) (Fin 2) ℂ) (x₀ : X) (hA : Continuous A)
    (h₀ : A x₀ = 1) (hs : ∀ x, (A x).IsHermitian) (hi : ∀ x, A x * J x = 1)
    {B : ℝ} (hB : 0 < B) (hab : ∀ x i j, ‖A x i j‖ ≤ B)
    (hjb : ∀ x i j, ‖J x i j‖ ≤ B) :
    ∀ x, IsKernelCoercive (A x) ((2 * B ^ 2)⁻¹ / (4 * B)) := by
  have hdetMul (x : X) : (A x).det * (J x).det = 1 := by
    rw [← Matrix.det_mul, hi, Matrix.det_one]
  have hdetNe (x : X) : ((A x).det).re ≠ 0 := by
    intro hh
    have hz : (A x).det = 0 := Complex.ext hh (hermitian_det_real (hs x))
    have hm := hdetMul x
    simp [hz] at hm
  have hc (i j : Fin 2) : Continuous fun x => A x i j :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  have hdc : Continuous fun x => (A x).det := by
    simp only [Matrix.det_fin_two]
    exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  have hdetPos (x : X) : 0 < ((A x).det).re := by
    apply positive_of_continuous_ne_zero
      (Complex.continuous_re.comp hdc) hdetNe x₀ _ x
    simp [h₀]
  have hdiagNe (x : X) : (A x 0 0).re ≠ 0 := by
    intro hh
    have hd := hdetPos x
    rw [hermitian_det_formula (hs x), hh, zero_mul, zero_sub] at hd
    exact (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _))) hd
  have hdiagPos (x : X) : 0 < (A x 0 0).re := by
    have hh : Continuous fun y => (A y 0 0).re := Complex.continuous_re.comp (hc 0 0)
    apply positive_of_continuous_ne_zero hh hdiagNe x₀ _ x
    simp [h₀]
  let δ := (2 * B ^ 2)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  intro x
  have hnormDet : ‖(J x).det‖ ≤ 2 * B ^ 2 := by
    rw [Matrix.det_fin_two]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul]
    nlinarith only [mul_le_mul (hjb x 0 0) (hjb x 1 1) (norm_nonneg _) hB.le,
      mul_le_mul (hjb x 0 1) (hjb x 1 0) (norm_nonneg _) hB.le]
  have hdetNorm : ‖(A x).det‖ = ((A x).det).re := by
    have hh : (((A x).det).re : ℂ) = (A x).det :=
      Complex.ext rfl (by simp [hermitian_det_real (hs x)])
    calc
      _ = ‖(((A x).det).re : ℂ)‖ := congrArg norm hh.symm
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hdetPos x)]
  have hunit := congrArg norm (hdetMul x)
  rw [norm_mul, norm_one, hdetNorm] at hunit
  have hlow : δ ≤ ((A x).det).re := by
    dsimp [δ]
    rw [← one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * B ^ 2)).mpr
    calc
      1 = ((A x).det).re * ‖(J x).det‖ := hunit.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hnormDet (hdetPos x).le
  have ha := (Complex.re_le_norm _).trans (hab x 0 0)
  have hd := (Complex.re_le_norm _).trans (hab x 1 1)
  have he := hermitian_det_formula (hs x)
  have hγ : 0 < δ / (4 * B) := by positivity
  apply coercive_of_shifted_det (hs x)
  · apply (div_lt_iff₀ (by positivity : 0 < 4 * B)).mpr
    nlinarith only [hlow, he, sq_nonneg ‖A x 0 1‖,
      mul_le_mul_of_nonneg_left hd (hdiagPos x).le, hδ, mul_pos hB (hdiagPos x)]
  · have hh : δ / (4 * B) * (4 * B) = δ :=
      div_mul_cancel₀ _ (by positivity : 4 * B ≠ 0)
    nlinarith only [hlow, hh, sq_nonneg (δ / (4 * B)),
      mul_le_mul_of_nonneg_left (add_le_add ha hd) hγ.le,
      mul_pos hγ hB]

end SigmaModel.ObsIsometry
