module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Continuum transforms for the plane Green gradient

The cosine and sine integrals give the leading term at L2593 and L2597
in the angular-slice proof. The radial majorant controls the slice error.
The complex exponential integral is adapted from the formalization of the four-dimensional model,
`GreenComparison.lean` (`expCosIntegral`).

-/

public section

open MeasureTheory Set Real
open scoped Topology

namespace SigmaModel.Bg.GreenBounds

private theorem exponential_angular_laplace {m : ℝ} (hm : 0 < m) (b : ℝ) :
    let a : ℂ := -(m : ℂ) + (b : ℂ) * Complex.I
    let F (t : ℝ) := Complex.exp (a * t)
    IntegrableOn F (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), F t) =
        ((m : ℂ) + (b : ℂ) * Complex.I) / (m ^ 2 + b ^ 2 : ℝ) := by
  intro a F
  have ha : a.re = -m := by simp [a]
  have hain : a.re < 0 := ha ▸ neg_lt_zero.mpr hm
  refine ⟨integrableOn_exp_mul_complex_Ioi hain 0, ?_⟩
  change (∫ t in Ioi (0 : ℝ), Complex.exp (a * t)) = _
  rw [integral_exp_mul_complex_Ioi hain 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hden : (m ^ 2 + b ^ 2 : ℝ) ≠ 0 := by positivity
  have ha₀ : a ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at ha
    linarith
  push_cast
  have hd' : (m : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
  field_simp [ha₀, hd']
  dsimp [a]
  linear_combination -(b : ℂ) ^ 2 * Complex.I_sq

/-- The even cosine transform of the continuum slice. -/
theorem continuum_slice_cos {m : ℝ} (hm : 0 < m) (b : ℝ) :
    (∫ t : ℝ, Real.exp (-m * |t|) * Real.cos (b * |t|)) = 2 * m / (m ^ 2 + b ^ 2) := by
  let a : ℂ := -(m : ℂ) + (b : ℂ) * Complex.I
  have h := exponential_angular_laplace hm b
  have hre (t : ℝ) : (Complex.exp (a * t)).re = Real.exp (-m * t) * Real.cos (b * t) := by
    rw [Complex.exp_re]
    simp [a, Complex.mul_re, Complex.mul_im]
  have hi := congrArg Complex.re h.2
  have hI : (∫ t in Ioi (0 : ℝ), (Complex.exp (a * t)).re) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (a * t)).re := integral_re h.1
  rw [← hI] at hi
  simp only [hre, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hi
  rw [integral_comp_abs (f := fun r => Real.exp (-m * r) * Real.cos (b * r))]
  change 2 * (∫ t in Ioi (0 : ℝ), Real.exp (-m * t) * Real.cos (b * t)) = _
  rw [hi]
  ring

/-- The even sine transform of the continuum slice. -/
theorem continuum_slice_sin {m : ℝ} (hm : 0 < m) (b : ℝ) :
    (∫ t : ℝ, Real.exp (-m * |t|) * Real.sin (b * |t|)) = 2 * b / (m ^ 2 + b ^ 2) := by
  let a : ℂ := -(m : ℂ) + (b : ℂ) * Complex.I
  have h := exponential_angular_laplace hm b
  have him (t : ℝ) : (Complex.exp (a * t)).im = Real.exp (-m * t) * Real.sin (b * t) := by
    rw [Complex.exp_im]
    simp [a, Complex.mul_re, Complex.mul_im]
  have hi := congrArg Complex.im h.2
  have hI : (∫ t in Ioi (0 : ℝ), (Complex.exp (a * t)).im) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (a * t)).im := integral_im h.1
  rw [← hI] at hi
  simp only [him, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_re, Complex.mul_im,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add] at hi
  rw [integral_comp_abs (f := fun r => Real.exp (-m * r) * Real.sin (b * r))]
  change 2 * (∫ t in Ioi (0 : ℝ), Real.exp (-m * t) * Real.sin (b * t)) = _
  rw [hi]
  ring


private theorem exponential_abs_moment (k : ℕ) {m : ℝ} (hm : 0 < m) :
    (∫ t : ℝ, |t| ^ k * Real.exp (-m * |t|)) =
      2 * ((1 / m) ^ (k + 1) * (k.factorial : ℝ)) := by
  rw [integral_comp_abs (f := fun t : ℝ => t ^ k * Real.exp (-m * t))]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ) + 1) (by positivity) hm
  rw [show ((k : ℝ) + 1 - 1) = k by ring, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_succ] at h
  simp only [Real.rpow_natCast, ← neg_mul] at h
  change 2 * (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-m * t)) = _
  rw [h]

private theorem exponential_abs_moment_integrable (k : ℕ) {m : ℝ} (hm : 0 < m) :
    Integrable (fun t : ℝ => |t| ^ k * Real.exp (-m * |t|)) := by
  by_contra! h
  have he := exponential_abs_moment k hm
  rw [integral_undef h] at he
  have hp : 0 < 2 * ((1 / m) ^ (k + 1) * (k.factorial : ℝ)) := by positivity
  exact hp.ne' he.symm

/-- The absolute radial majorant for the slice error has integral of order `m⁻²`. -/
theorem continuum_slice_error_majorant (A : ℝ) (m : ℝ) (hm : 0 < m) :
    let F (q : ℝ) := (A * |q| + 4 * m * |q| ^ 2) * Real.exp (-(m / 10) * |q|)
    Integrable F ∧
      (∫ q, F q) = (200 * A + 16000) / m ^ 2 := by
  intro F
  have hm' : 0 < m / 10 := by positivity
  have h₁ := (exponential_abs_moment_integrable 1 hm').const_mul A
  have h₂ := (exponential_abs_moment_integrable 2 hm').const_mul (4 * m)
  have he : F = fun q => A * (|q| ^ 1 * Real.exp (-(m / 10) * |q|)) +
      (4 * m) * (|q| ^ 2 * Real.exp (-(m / 10) * |q|)) := by
    funext q
    dsimp [F]
    ring
  rw [he]
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    exponential_abs_moment 1 hm', exponential_abs_moment 2 hm']
  norm_num [Nat.factorial]
  field_simp
  ring

theorem integrable_exponential_abs {m : ℝ} (hm : 0 < m) :
    Integrable (fun q : ℝ => Real.exp (-m * |q|)) := by
  simpa only [pow_zero, one_mul] using exponential_abs_moment_integrable 0 hm

end SigmaModel.Bg.GreenBounds
