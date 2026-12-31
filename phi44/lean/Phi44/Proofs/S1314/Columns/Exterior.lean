module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Contraction and exterior multiplication by a real one-form

The pointwise norm identity for the commutator in paper lines 5174–5176.
-/

open scoped BigOperators

namespace Phi44.Proofs.Columns

variable {I : Type*} [Fintype I]

private theorem wedge_real (a z : I → ℝ) :
    (∑ x, a x * z x) ^ 2 + (1 / 2) * ∑ x, ∑ y, (a x * z y - a y * z x) ^ 2 =
      (∑ x, a x ^ 2) * (∑ x, z x ^ 2) := by
  have he (x y : I) : (a x * z y - a y * z x) ^ 2 =
      a x ^ 2 * z y ^ 2 + a y ^ 2 * z x ^ 2 - 2 * ((a x * z x) * (a y * z y)) := by ring
  have h₁ : ∑ x, ∑ y, a x ^ 2 * z y ^ 2 = (∑ x, a x ^ 2) * ∑ y, z y ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h₂ : ∑ x, ∑ y, a y ^ 2 * z x ^ 2 = (∑ x, a x ^ 2) * ∑ y, z y ^ 2 := by
    rw [Finset.sum_comm, h₁]
  have h₃ : ∑ x, ∑ y, 2 * ((a x * z x) * (a y * z y)) = 2 * (∑ x, a x * z x) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₂, h₃]
  ring

public theorem wedge_complex (a : I → ℝ) (z : I → ℂ) :
    ‖∑ x, (a x : ℂ) * z x‖ ^ 2 +
      (1 / 2) * ∑ x, ∑ y, ‖(a x : ℂ) * z y - (a y : ℂ) * z x‖ ^ 2 =
      (∑ x, a x ^ 2) * ∑ x, ‖z x‖ ^ 2 := by
  have hn (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [hn, Complex.re_sum, Complex.im_sum, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, Finset.sum_add_distrib]
  have hr := wedge_real a (fun x => (z x).re)
  have hi := wedge_real a (fun x => (z x).im)
  linear_combination hr + hi

end Phi44.Proofs.Columns
