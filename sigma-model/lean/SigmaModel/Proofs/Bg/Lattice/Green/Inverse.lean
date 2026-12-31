module

public import SigmaModel.Proofs.Bg.Lattice.Green.Fourier

/-!
# Uniqueness and square symmetry of the torus Green row

Auxiliary results for `TorusGreen`, `TorusGreenDoubling` and `TorusGreenSquares`.
The mean-zero normalization and square symmetry are used at L2513.
-/

public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SigmaModel.Bg.TorusGreenLemmas

variable {t w : ℕ} [NeZero t] [NeZero w]

@[expose] noncomputable def greenMatrix : Matrix (Site t w) (Site t w) ℝ :=
  fun x y => torusGreen (y - x)

theorem greenMatrix_transpose : (greenMatrix (t := t) (w := w))ᵀ = greenMatrix := by
  ext x y
  change torusGreen (x - y) = torusGreen (y - x)
  rw [← neg_sub y x, green_even]

theorem laplacian_greenMatrix :
    ((siteGradient t w)ᵀ * siteGradient t w) * greenMatrix =
      (1 : Matrix (Site t w) (Site t w) ℝ) -
        Matrix.of (fun _ _ : Site t w => ((t : ℝ) * w)⁻¹) := by
  ext x y
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
  change (((siteGradient t w)ᵀ * siteGradient t w) *ᵥ (fun z => torusGreen (y - z))) x =
    (if x = y then 1 else 0) - ((t : ℝ) * w)⁻¹
  rw [laplacian_apply]
  have hfun : (fun z : Site t w => torusGreen (y - z)) = fun z => torusGreen (z - y) := by
    funext z
    rw [← neg_sub z y, green_even]
  rw [hfun]
  have h := laplacian_green (x - y)
  simp only [sub_eq_zero] at h
  rw [← h]
  unfold laplacian
  congr 1
  funext i
  simp only [show x + step t w i - y = x - y + step t w i by abel,
    show x - step t w i - y = x - y - step t w i by abel]

theorem greenMatrix_laplacian :
    greenMatrix * ((siteGradient t w)ᵀ * siteGradient t w) =
      (1 : Matrix (Site t w) (Site t w) ℝ) -
        Matrix.of (fun _ _ : Site t w => ((t : ℝ) * w)⁻¹) := by
  let J : Matrix (Site t w) (Site t w) ℝ := Matrix.of (fun _ _ => ((t : ℝ) * w)⁻¹)
  have h := congrArg Matrix.transpose (laplacian_greenMatrix (t := t) (w := w))
  have hJ : Jᵀ = J := rfl
  change _ = (1 - J)ᵀ at h
  simpa only [transpose_mul, greenMatrix_transpose, transpose_transpose, transpose_sub,
    transpose_one, hJ] using h

/-- The Laplacian has a unique inverse on mean-zero functions. -/
theorem laplacian_mean_zero_inj (f h : Site t w → ℝ)
    (hf : (∑ x, f x) = 0) (hh : (∑ x, h x) = 0)
    (he : ∀ x, laplacian f x = laplacian h x) : f = h := by
  let A := (siteGradient t w)ᵀ * siteGradient t w
  let G : Matrix (Site t w) (Site t w) ℝ := greenMatrix
  let J : Matrix (Site t w) (Site t w) ℝ := fun _ _ => ((t : ℝ) * w)⁻¹
  have hGA : G * A = 1 - J := greenMatrix_laplacian
  have mean (u : Site t w → ℝ) (hu : (∑ x, u x) = 0) : (G * A) *ᵥ u = u := by
    rw [hGA, sub_mulVec, one_mulVec]
    have hJ : J *ᵥ u = 0 := by
      funext x
      change (∑ y, ((t : ℝ) * w)⁻¹ * u y) = 0
      rw [← mul_sum, hu, mul_zero]
    rw [hJ, sub_zero]
  have huv : A *ᵥ f = A *ᵥ h := by
    funext x
    exact (laplacian_apply f x).trans ((he x).trans (laplacian_apply h x).symm)
  calc
    f = (G * A) *ᵥ f := (mean f hf).symm
    _ = (G * A) *ᵥ h := by simp only [← mulVec_mulVec, huv]
    _ = h := mean h hh

private theorem square_steps {s : ℕ} [NeZero s] (i : Fin 2) :
    torusGreen (step s s i) = torusGreen (step s s 0) := by
  fin_cases i
  · rfl
  · exact green_swap (step s s 0)

theorem square_step_value {s : ℕ} [NeZero s] (i : Fin 2) :
    torusGreen (step s s i) =
      torusGreen (0 : Site s s) - (1 - ((s : ℝ) * s)⁻¹) / 4 := by
  have h := laplacian_green (0 : Site s s)
  simp only [laplacian, zero_add, zero_sub, green_even, Fin.sum_univ_two, square_steps,
    ite_true, eq_self] at h
  rw [square_steps i]
  linarith

end SigmaModel.Bg.TorusGreenLemmas
