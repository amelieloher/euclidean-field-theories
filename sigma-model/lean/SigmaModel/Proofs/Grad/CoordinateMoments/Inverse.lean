module

public import SigmaModel.Proofs.Bg.Kernels.Resolvent.CombesThomas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# GradCoordinateMoments: decay of the inverse of a real symmetric matrix
P2:L3122–3125, L3139. The real form of the symmetric Combes–Thomas estimate, for a
pseudo-distance given as a function. It has no hypotheses of the gradient part.
-/

public section

namespace SigmaModel.GradCoordinateMoments

open Finset Matrix

/-- A real symmetric matrix with a lower bound `γ` and a bounded weighted second moment of its
rows is invertible, and its inverse decays exponentially. The rate depends only on `a, γ, M`. -/
theorem abs_inv_apply_le_exp {a γ M : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hM : 0 ≤ M)
    (ι : Type) [Fintype ι] [DecidableEq ι] (δ : ι → ι → ℝ) (h0 : ∀ x, δ x x = 0)
    (hs : ∀ x y, δ x y = δ y x) (ht : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (A : Matrix ι ι ℝ) (hA : ∀ x y, A x y = A y x)
    (hlow : ∀ v : ι → ℝ, γ * ∑ x, v x ^ 2 ≤ ∑ x, ∑ y, v x * A x y * v y)
    (hmom : ∀ x, ∑ y, δ x y ^ 2 * Real.exp (a * δ x y) * |A x y| ≤ M) :
    IsUnit A.det ∧ ∀ x y, |A⁻¹ x y| ≤
      2 * γ⁻¹ * Real.exp (-(min a (Real.sqrt (γ / (2 * (M + 1))))) * δ x y) := by
  let : PseudoMetricSpace ι :=
    { dist := δ
      dist_self := h0
      dist_comm := hs
      dist_triangle := ht }
  let Ac : Matrix ι ι ℂ := A.map Complex.ofRealHom
  have hAc (x y : ι) : Ac x y = (A x y : ℂ) := rfl
  have hherm : Ac.IsHermitian := by
    ext x y
    rw [conjTranspose_apply, hAc, hAc, Complex.star_def, Complex.conj_ofReal, hA]
  have hco : Bg.IsKernelCoercive Ac γ := by
    intro v
    have hre : (∑ x, star (v x) * (Ac *ᵥ v) x).re =
        (∑ x, ∑ y, (v x).re * A x y * (v y).re) +
          ∑ x, ∑ y, (v x).im * A x y * (v y).im := by
      rw [Complex.re_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [mulVec, dotProduct, mul_sum, Complex.re_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [hAc]
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hn : (∑ x, ‖v x‖ ^ 2) = (∑ x, (v x).re ^ 2) + ∑ x, (v x).im ^ 2 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hre, hn, mul_add]
    exact add_le_add (hlow _) (hlow _)
  have hm (x : ι) : ∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * ‖Ac x y‖ ≤ M := by
    refine le_of_eq_of_le (sum_congr rfl fun y _ => ?_) (hmom x)
    rw [hAc, Complex.norm_real, Real.norm_eq_abs]
    rfl
  obtain ⟨-, h⟩ := Bg.SymmetricCombesThomas.proof a γ M ha hγ hM
  obtain ⟨hu, hb⟩ := h ι Ac hherm hco hm 0 le_rfl
  have hB : Ac + ((0 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) = Ac := by simp
  rw [hB] at hu hb
  have hdet : IsUnit A.det := by
    have h1 := (isUnit_iff_isUnit_det Ac).mp hu
    have h2 : Ac.det = (A.det : ℂ) := (RingHom.map_det Complex.ofRealHom A).symm
    rw [h2, isUnit_iff_ne_zero, Complex.ofReal_ne_zero] at h1
    exact isUnit_iff_ne_zero.mpr h1
  have hinv : Ac⁻¹ = (A⁻¹).map Complex.ofRealHom := by
    refine inv_eq_left_inv ?_
    change (A⁻¹).map Complex.ofRealHom * A.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, nonsing_inv_mul A hdet]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨hdet, fun x y => ?_⟩
  have h3 := hb x y
  rw [hinv, add_zero] at h3
  refine le_of_eq_of_le ?_ h3
  change |A⁻¹ x y| = ‖((A⁻¹ x y : ℝ) : ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs]

end SigmaModel.GradCoordinateMoments
