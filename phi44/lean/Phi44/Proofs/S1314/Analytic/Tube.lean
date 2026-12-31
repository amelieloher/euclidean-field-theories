module

public import Phi44.Statements.S1314.InfVol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Width of the tube in Lemma 13.8

The numerical estimate in line 4720 holds with the absolute choice (c=1/4).
-/

public section

namespace Phi44.Proofs

private theorem cosh_sub_one_le_sq {x : ℝ} (hx : x ^ 2 ≤ 1) :
    Real.cosh x - 1 ≤ x ^ 2 := by
  have hn : 0 ≤ x ^ 2 / 2 := by positivity
  have hd : 0 < 1 - x ^ 2 / 2 := by linarith
  have he := (Real.cosh_le_exp_half_sq x).trans
    (Real.exp_bound_div_one_sub_of_interval hn (by linarith))
  have hdiv : 1 / (1 - x ^ 2 / 2) ≤ 1 + x ^ 2 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  linarith [he.trans hdiv]

/-- The sum of the four losses in the numerical-range estimate is at most
half the spectral shift (R^{-2}) on the tube of Lemma 13.8. -/
theorem tube_cosh_loss {R : ℝ} (hR : 0 < R) {z : Fin 4 → ℂ}
    (hz : z ∈ imTube ((1 / 4 : ℝ) / max R 1)) :
    2 * (∑ k : Fin 4, (Real.cosh (z k).im - 1)) ≤ 1 / (2 * R ^ 2) := by
  let S := ∑ k : Fin 4, (z k).im ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : √S < (1 / 4 : ℝ) / max R 1 := hz
  have hsqrt := Real.sq_sqrt hS
  have hsmall : √S ≤ 1 / 4 :=
    hx.le.trans (div_le_self (by norm_num) (le_max_right _ _))
  have hscaled : √S ≤ (1 / 4 : ℝ) / R :=
    hx.le.trans (div_le_div_of_nonneg_left (by norm_num) hR (le_max_left _ _))
  have hSsmall : S ≤ (1 / 4 : ℝ) ^ 2 := hsqrt ▸
    pow_le_pow_left₀ (Real.sqrt_nonneg S) hsmall 2
  have hSscaled : S ≤ ((1 / 4 : ℝ) / R) ^ 2 := hsqrt ▸
    pow_le_pow_left₀ (Real.sqrt_nonneg S) hscaled 2
  have hterms : ∑ k : Fin 4, (Real.cosh (z k).im - 1) ≤ S := by
    apply Finset.sum_le_sum
    intro k hk
    have hkS : (z k).im ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun j : Fin 4 => (z j).im ^ 2)
        (fun j _ => sq_nonneg (z j).im) hk
    exact cosh_sub_one_le_sq (hkS.trans (hSsmall.trans (by norm_num)))
  calc
    2 * (∑ k : Fin 4, (Real.cosh (z k).im - 1)) ≤ 2 * S := by linarith
    _ ≤ 2 * ((1 / 4 : ℝ) / R) ^ 2 := by linarith
    _ ≤ 1 / (2 * R ^ 2) := by
      field_simp
      norm_num

private theorem re_phase_pair (z a : ℂ) :
    (Complex.exp (Complex.I * z) * a +
        Complex.exp (-(Complex.I * z)) * star a).re =
      2 * Real.cosh z.im * (Complex.exp (Complex.I * (z.re : ℂ)) * a).re := by
  let q := Complex.I * (z.re : ℂ)
  have hz : Complex.I * z = (-(z.im : ℂ)) + q := by
    apply Complex.ext <;> simp [q, Complex.mul_re, Complex.mul_im]
  have hq : star q = -q := by
    apply Complex.ext <;> simp [q, Complex.mul_re, Complex.mul_im]
  have hneg : -(Complex.I * z) = (z.im : ℂ) + star q := by rw [hz, hq, neg_add, neg_neg]
  rw [hneg, hz, Complex.exp_add, Complex.exp_add,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  change ((Real.exp (-z.im) : ℂ) * Complex.exp q * a +
    (Real.exp z.im : ℂ) * Complex.exp (star q) * star a).re =
    2 * Real.cosh z.im * (Complex.exp q * a).re
  have hc : Complex.exp (star q) * star a = star (Complex.exp q * a) := by
    calc
      _ = star (Complex.exp q) * star a := by rw [show Complex.exp (star q) =
          star (Complex.exp q) from Complex.exp_conj q]
      _ = _ := by rw [star_mul, mul_comm]
  rw [mul_assoc, mul_assoc, hc]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.star_def, Complex.conj_re]
  rw [Real.cosh_eq]
  ring

/-- The four conjugate shift pairs change the real part of the quadratic
form by at most the loss in line 4720. Here `a k` is the matrix element of the
forward shift, and the backward shift has the conjugate matrix element. -/
theorem tube_phase_pair_loss {R : ℝ} (hR : 0 < R) {z : Fin 4 → ℂ}
    (hz : z ∈ imTube ((1 / 4 : ℝ) / max R 1)) (a : Fin 4 → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ k, ‖a k‖ ≤ B) :
    (∑ k : Fin 4, ((Complex.exp (Complex.I * z k) * a k +
        Complex.exp (-(Complex.I * z k)) * star (a k)).re -
        2 * (Complex.exp (Complex.I * ((z k).re : ℂ)) * a k).re)) ≤
      (1 / (2 * R ^ 2)) * B := by
  calc
    _ ≤ ∑ k : Fin 4, (2 * (Real.cosh (z k).im - 1)) * B := by
      apply Finset.sum_le_sum
      intro k _
      rw [re_phase_pair]
      have hfactor : 0 ≤ 2 * (Real.cosh (z k).im - 1) :=
        mul_nonneg (by norm_num) (sub_nonneg.mpr (by
          rw [Real.cosh_eq]
          linarith [Real.add_one_le_exp (z k).im, Real.add_one_le_exp (-(z k).im)]))
      have hphase : (Complex.exp (Complex.I * ((z k).re : ℂ)) * a k).re ≤ B := by
        apply (Complex.re_le_norm _).trans
        simpa only [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul] using ha k
      calc
        _ = 2 * (Real.cosh (z k).im - 1) *
            (Complex.exp (Complex.I * ((z k).re : ℂ)) * a k).re := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hphase hfactor
    _ = (2 * ∑ k : Fin 4, (Real.cosh (z k).im - 1)) * B := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (tube_cosh_loss hR hz) hB

end Phi44.Proofs
