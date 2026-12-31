module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Taylor remainders for GaussCompletion

The discrete characteristic-function comparison for the Gaussian law at L8236.
-/

@[expose] public section

namespace SigmaModel.Bg.GaussCompletion

open Complex

/-- The quadratic Taylor polynomial of the imaginary exponential. -/
noncomputable def charPolynomial (t : ℝ) : ℂ :=
  1 + I * (t : ℂ) - ((t ^ 2 / 2 : ℝ) : ℂ)

private lemma charPolynomial_eq_sum (t : ℝ) :
    charPolynomial t = ∑ k ∈ Finset.range 3, (I * (t : ℂ)) ^ k / ↑k.factorial := by
  simp [charPolynomial, Finset.sum_range_succ, mul_pow, I_sq]
  ring

lemma norm_char_remainder (t : ℝ) :
    ‖exp (I * (t : ℂ)) - charPolynomial t‖ ≤ (4 + Real.exp 1) * |t| ^ 3 := by
  have hn : ‖I * (t : ℂ)‖ = |t| := by simp
  by_cases h : |t| ≤ 1
  · rw [charPolynomial_eq_sum]
    exact (Complex.norm_exp_sub_sum_le_norm_mul_exp _ 3).trans (by
      rw [hn]
      have he := Real.exp_le_exp.mpr h
      nlinarith [mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg t) 3),
        pow_nonneg (abs_nonneg t) 3])
  · have ht : 1 ≤ |t| := le_of_lt (lt_of_not_ge h)
    have he : ‖exp (I * (t : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h₂ : (0 : ℝ) ≤ t ^ 2 / 2 := by positivity
    have hp : ‖charPolynomial t‖ ≤ 1 + |t| + |t| ^ 2 / 2 := by
      have h₀ : ‖(1 : ℂ) + I * (t : ℂ)‖ ≤ 1 + |t| := by
        simpa only [norm_one, hn] using norm_add_le (1 : ℂ) (I * (t : ℂ))
      calc
        _ ≤ ‖(1 : ℂ) + I * (t : ℂ)‖ + ‖((t ^ 2 / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ _ := by simpa [hn, abs_of_nonneg h₂, sq_abs] using add_le_add_right h₀ (t ^ 2 / 2)
    calc
      _ ≤ ‖exp (I * (t : ℂ))‖ + ‖charPolynomial t‖ := norm_sub_le _ _
      _ ≤ 1 + (1 + |t| + |t| ^ 2 / 2) := by rw [he]; exact add_le_add_right hp _
      _ ≤ (4 + Real.exp 1) * |t| ^ 3 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) (abs_nonneg t),
          mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg |t|),
          mul_nonneg (le_of_lt (Real.exp_pos 1)) (pow_nonneg (abs_nonneg t) 3)]

lemma abs_exp_neg_sub_linear {s : ℝ} (hs : 0 ≤ s) :
    |Real.exp (-s) - (1 - s)| ≤ 3 * s ^ 2 := by
  by_cases h : s ≤ 1
  · have hh : |(-s : ℝ)| ≤ 1 := by simpa [abs_of_nonneg hs] using h
    have hc := Real.abs_exp_sub_one_sub_id_le hh
    rw [neg_sq] at hc
    have he : Real.exp (-s) - (1 - s) = Real.exp (-s) - 1 - (-s) := by ring
    rw [he]
    nlinarith [hc, sq_nonneg s]
  · have ht : 1 ≤ s := le_of_lt (lt_of_not_ge h)
    have he₁ : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    have he₂ := Real.exp_pos (-s)
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp (-s) - (1 - s))]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) hs]

/-- The scalar characteristic function of a centered Gaussian of variance `r`. -/
noncomputable def gaussianChar (r : ℝ) : ℂ :=
  exp ((-r / 2 : ℝ) : ℂ)

/-- The characteristic function after adding an independent Gaussian given the data. -/
noncomputable def dampedChar (t r : ℝ) : ℂ :=
  gaussianChar r * exp (I * (t : ℂ))

@[fun_prop] lemma continuous_gaussianChar : Continuous gaussianChar := by
  unfold gaussianChar
  fun_prop

@[fun_prop] lemma continuous_dampedChar :
    Continuous (fun tr : ℝ × ℝ => dampedChar tr.1 tr.2) := by
  unfold dampedChar
  fun_prop

lemma norm_gaussianChar {r : ℝ} (hr : 0 ≤ r) : ‖gaussianChar r‖ ≤ 1 := by
  rw [gaussianChar, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
  linarith

lemma norm_dampedChar (t : ℝ) {r : ℝ} (hr : 0 ≤ r) : ‖dampedChar t r‖ ≤ 1 := by
  rw [dampedChar, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact norm_gaussianChar hr

lemma gaussianChar_add (a b : ℝ) : gaussianChar (a + b) = gaussianChar a * gaussianChar b := by
  rw [gaussianChar, gaussianChar, gaussianChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_gaussianChar_remainder {b r : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b) :
    ‖gaussianChar r * (1 - ((b - r) / 2 : ℝ)) - gaussianChar b‖ ≤ 3 * b ^ 2 := by
  have hsplit : gaussianChar b = gaussianChar r * gaussianChar (b - r) := by
    rw [← gaussianChar_add]
    congr 1
    ring
  rw [hsplit, ← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_gaussianChar hr)).trans ?_
  have he : (1 - ((b - r) / 2 : ℝ) - gaussianChar (b - r) : ℂ) =
      ((1 - (b - r) / 2 - Real.exp (-((b - r) / 2)) : ℝ) : ℂ) := by
    rw [gaussianChar, ← Complex.ofReal_exp]
    push_cast
    congr 2
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  refine (abs_exp_neg_sub_linear (by linarith : 0 ≤ (b - r) / 2)).trans ?_
  have hle : (b - r) / 2 ≤ b := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ b + (b - r) / 2 by linarith)]

end SigmaModel.Bg.GaussCompletion
