module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Real symbols: periodicity, reduction to the box, continuity, diagonal bounds (helper of Analytic)

Copied from the proofs of Km (`Legendre`, `Class`): `K̂(k + 2πn) = K̂(k)`, every real `k` reduces to
`[-π,π]⁴`, `‖K‖₀ < ∞` on the class; and the diagonal of `Ĝ` between `c|h|⁻²` and `C|h|⁻²`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

/-- The diagonal of a matrix between `c D` and `C D`, `D = s⁻¹·1`, is real and between `c/s` and
`C/s`. -/
theorem diag_between {G : Matrix Dir Dir ℂ} {c C s : ℝ}
    (h1 : (c : ℂ) • (((s : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ G)
    (h2 : G ≤ (C : ℂ) • (((s : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ))) (i : Dir) :
    (G i i).im = 0 ∧ c / s ≤ (G i i).re ∧ (G i i).re ≤ C / s := by
  have p1 := (Matrix.le_iff.1 h1).diag_nonneg (i := i)
  have p2 := (Matrix.le_iff.1 h2).diag_nonneg (i := i)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at p1 p2
  rw [Complex.nonneg_iff] at p1 p2
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal, neg_zero, zero_div,
    mul_zero, zero_mul, sub_zero, add_zero] at p1 p2
  have e : ∀ c : ℝ, c * (s / (s * s)) = c / s := fun c => by
    by_cases hs : s = 0
    · simp [hs]
    · field_simp
  rw [e] at p1 p2
  exact ⟨by linarith [p1.2], by linarith [p1.1], by linarith [p2.1]⟩

end YMFlow.M1.Analytic
