module

public import SigmaModel.Statements.FormCalc.Score

/-!
# Real and imaginary score components

The decomposition of the rotation score at L5425.
-/

public section

namespace SigmaModel.FormCalc

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem rotScore_re (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (f : ι → ℂ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : ι → Amb n) :
    (rotScore β c g f A u).re = rotScore β c g (fun x => (f x).re) A u := by
  simp [rotScore, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.re_sum]

theorem rotScore_im (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (f : ι → ℂ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : ι → Amb n) :
    (rotScore β c g f A u).im = rotScore β c g (fun x => (f x).im) A u := by
  simp [rotScore, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_im, Complex.im_sum]

end SigmaModel.FormCalc
