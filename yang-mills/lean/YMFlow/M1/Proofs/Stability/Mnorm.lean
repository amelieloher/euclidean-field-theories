module

public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Normed
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc13

/-!
# Stability: the entrywise norm `mnorm` of `4 × 4` matrices and positive semidefinite matrices
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem mnorm_zero' : mnorm (0 : Matrix Dir Dir ℂ) = 0 := by simp [mnorm]

/-- A positive semidefinite matrix: `|A_ij| ≤ (A_ii + A_jj)/2`. -/
theorem psd_entry_le {A : Matrix Dir Dir ℂ} (hA : A.PosSemidef) (i j : Dir) :
    ‖A i j‖ ≤ ((A i i).re + (A j j).re) / 2 := by
  classical
  by_cases hij : i = j
  · subst hij
    have : (0 : ℝ) ≤ (A i i).re := by
      have := hA.diag_nonneg (i := i)
      exact (Complex.nonneg_iff.1 this).1
    have h2 : ‖A i i‖ = (A i i).re := by
      have := hA.diag_nonneg (i := i)
      obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 this
      rw [← Complex.re_add_im (A i i), ← h2]
      simp [abs_of_nonneg h1]
    rw [h2]; linarith
  · set a := A i j with ha
    by_cases h0 : a = 0
    · rw [h0]
      have := (Complex.nonneg_iff.1 (hA.diag_nonneg (i := i))).1
      have := (Complex.nonneg_iff.1 (hA.diag_nonneg (i := j))).1
      simp only [norm_zero]; linarith
    · set t : ℂ := star a / (‖a‖ : ℂ) with ht
      let x : Dir → ℂ := Pi.single i 1 - t • Pi.single j 1
      have hx := hA.dotProduct_mulVec_nonneg x
      have hji : A j i = star a := by
        have := hA.isHermitian.apply i j
        rw [ha, ← this, star_star]
      have hna : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      have hexp : star x ⬝ᵥ A *ᵥ x = A i i - t * a - star t * A j i + star t * t * A j j := by
        simp only [x, dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
          smul_eq_mul, Finset.sum_sub_distrib, star_sub, star_mul', Pi.star_apply, mul_sub,
          sub_mul]
        simp [ha]
        ring
      have hsq : star a * a = (‖a‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      have hta : t * a = (‖a‖ : ℂ) := by
        rw [ht, div_mul_eq_mul_div, hsq]
        field_simp
      have hnt : star t * t = 1 := by
        have hs : star t = a / (‖a‖ : ℂ) := by
          rw [ht, star_div₀, star_star]
          congr 1
          rw [Complex.star_def, Complex.conj_ofReal]
        rw [hs, ht, div_mul_div_comm, mul_comm, hsq]
        field_simp
      have hst : star t * star a = (‖a‖ : ℂ) := by
        rw [← star_mul', hta, Complex.star_def, Complex.conj_ofReal]
      rw [hexp, hji, hnt, hst, hta] at hx
      have h1 := (Complex.nonneg_iff.1 hx).1
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, one_mul] at h1
      linarith

theorem piOf_diag_re_le (h : Dir → ℂ) (i : Dir) : (piOf h i i).re ≤ 1 := by
  have := (Complex.nonneg_iff.1 ((Lib.Misc.projOf_psd h).diag_nonneg (i := i))).1
  unfold piOf
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
  linarith

/-- `0 ≤ C ≤ cΠ` gives a bound of the entries of `C` by `c`. -/
theorem mnorm_le_of_le_pi {C : Matrix Dir Dir ℂ} {c : ℝ} (hc : 0 ≤ c) (h : Dir → ℂ)
    (h0 : 0 ≤ C) (hle : C ≤ (c : ℂ) • piOf h) : mnorm C ≤ c := by
  have hP := (Matrix.nonneg_iff_posSemidef.1 h0)
  have hQ := (Matrix.le_iff.1 hle)
  have hd : ∀ i, (C i i).re ≤ c := by
    intro i
    have := (Complex.nonneg_iff.1 (hQ.diag_nonneg (i := i))).1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
    have h2 := piOf_diag_re_le h i
    nlinarith
  refine Lib.Misc.mnorm_le hc fun i j => ?_
  exact (psd_entry_le hP i j).trans (by linarith [hd i, hd j])

theorem mnorm_piOf_le (h : Dir → ℂ) : mnorm (piOf h) ≤ 2 := by
  refine Lib.Misc.mnorm_le (by norm_num) fun i j => ?_
  unfold piOf projOf
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(1 : Matrix Dir Dir ℂ) i j‖ ≤ 1 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hs : star h ⬝ᵥ h = ((∑ l, ‖h l‖ ^ 2 : ℝ) : ℂ) := by
    unfold dotProduct
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.star_apply]
    rw [Complex.star_def, Complex.conj_mul']
  set N : ℝ := ∑ l, ‖h l‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun l _ => sq_nonneg _
  have hle : ∀ l, ‖h l‖ ^ 2 ≤ N := fun l =>
    Finset.single_le_sum (f := fun l => ‖h l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l)
  have h2 : ‖(star h ⬝ᵥ h)⁻¹ * (h i * star h j)‖ ≤ 1 := by
    rw [hs, norm_mul, norm_inv, Complex.norm_real, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg hN0]
    have hj : ‖(star h) j‖ = ‖h j‖ := by simp
    rw [hj]
    by_cases hN1 : N = 0
    · simp [hN1]
    · have hNp : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hN1)
      rw [← div_eq_inv_mul, div_le_one hNp]
      nlinarith [hle i, hle j, sq_nonneg (‖h i‖ - ‖h j‖)]
  linarith

end YMFlow.M1.Stability
