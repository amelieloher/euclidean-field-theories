module

public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# One-dimensional Gaussian integrals with a wave (Step 2 of l.maxwell, 06:519-525)

For `t > 0`, `G = ∫ e^{-ts²-ias} ds = √(π/t) e^{-a²/4t}` (`integral_cexp_quadratic`), and two
integrations by parts (`∫ (E)' = 0`, `∫ (sE)' = 0`) give `∫ s² e^{-ts²-ias} ds = G (1/2t - a²/4t²)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace YMFlow.M2.Proofs.MaxwellCone

/-- `e^{-ts²} e^{-ias}`. -/
def Ew (t a s : ℝ) : ℂ := ((Real.exp (-t * s ^ 2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * a * s))

private lemma Ew_eq (t a s : ℝ) :
    Ew t a s = Complex.exp (-(t : ℂ) * (s : ℂ) ^ 2 + (-(Complex.I * a)) * s + 0) := by
  unfold Ew
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_Ew (t a s : ℝ) : ‖Ew t a s‖ = Real.exp (-t * s ^ 2) := by
  unfold Ew
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
  simp

theorem continuous_Ew (t a : ℝ) : Continuous (Ew t a) := by
  unfold Ew
  fun_prop

private lemma hasDerivAt_Ew (t a s : ℝ) :
    HasDerivAt (Ew t a) ((-(2 * t : ℂ)) * ((s : ℂ) * Ew t a s) + (-(Complex.I * a)) * Ew t a s) s := by
  have he : Ew t a = fun s : ℝ => Complex.exp (-(t : ℂ) * (s : ℂ) ^ 2 + (-(Complex.I * a)) * s + 0) :=
    funext (Ew_eq t a)
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
  have hq : HasDerivAt (fun s : ℝ => -(t : ℂ) * (s : ℂ) ^ 2 + (-(Complex.I * a)) * s + 0)
      (-(t : ℂ) * (2 * (s : ℂ) ^ 1 * 1) + (-(Complex.I * a)) * 1) s :=
    (((hs.pow 2).const_mul _).add (hs.const_mul _)).add_const 0
  have hc := hq.cexp
  rw [← he, ← Ew_eq] at hc
  convert hc using 1
  ring

theorem integrable_pow_Ew (t a : ℝ) (ht : 0 < t) (n : ℕ) :
    Integrable (fun s : ℝ => (s : ℂ) ^ n * Ew t a s) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq ht (s := (n : ℝ))
    (by have := n.cast_nonneg (α := ℝ); linarith)).norm
  refine h.mono' (by have := continuous_Ew t a; fun_prop) (Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, norm_Ew, norm_mul, Real.rpow_natCast, norm_pow,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem integrable_Ew (t a : ℝ) (ht : 0 < t) : Integrable (Ew t a) := by
  simpa using integrable_pow_Ew t a ht 0

/-- `∫ e^{-ts²-ias} ds = √(π/t) e^{-a²/4t}`. -/
theorem integral_Ew (t a : ℝ) (ht : 0 < t) :
    ∫ s : ℝ, Ew t a s = ((Real.sqrt (Real.pi / t) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ) := by
  have hb : (-(t : ℂ)).re < 0 := by simpa using ht
  simp_rw [Ew_eq]
  rw [integral_cexp_quadratic hb]
  push_cast
  congr 1
  · have := Complex.ofReal_cpow (x := Real.pi / t) (by positivity) (1 / 2)
    push_cast at this
    rw [Real.sqrt_eq_rpow, this, neg_neg]
  · congr 1
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    rw [Complex.I_sq]
    ring

private lemma ibp1 (t a : ℝ) (ht : 0 < t) :
    (-(2 * t : ℂ)) * (∫ s : ℝ, (s : ℂ) * Ew t a s) + (-(Complex.I * a)) * ∫ s : ℝ, Ew t a s = 0 := by
  have i1 : Integrable (fun s : ℝ => (s : ℂ) * Ew t a s) := by
    simpa using integrable_pow_Ew t a ht 1
  have i0 := integrable_Ew t a ht
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_Ew t a)
    ((i1.const_mul _).add (i0.const_mul _)) i0
  rw [integral_add (i1.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul] at h
  exact h

private lemma ibp2 (t a : ℝ) (ht : 0 < t) :
    (∫ s : ℝ, Ew t a s) + (-(2 * t : ℂ)) * (∫ s : ℝ, (s : ℂ) ^ 2 * Ew t a s) +
      (-(Complex.I * a)) * (∫ s : ℝ, (s : ℂ) * Ew t a s) = 0 := by
  have i1 : Integrable (fun s : ℝ => (s : ℂ) * Ew t a s) := by
    simpa using integrable_pow_Ew t a ht 1
  have i2 := integrable_pow_Ew t a ht 2
  have i0 := integrable_Ew t a ht
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun s : ℝ => (s : ℂ) * Ew t a s)
    (f' := fun s : ℝ => Ew t a s + (-(2 * t : ℂ)) * ((s : ℂ) ^ 2 * Ew t a s) +
      (-(Complex.I * a)) * ((s : ℂ) * Ew t a s))
    (fun s => ?_) ((i0.add (i2.const_mul _)).add (i1.const_mul _)) i1
  · have j0 : Integrable (fun s : ℝ => Ew t a s) := i0
    have j2 : Integrable (fun s : ℝ => (-(2 * t : ℂ)) * ((s : ℂ) ^ 2 * Ew t a s)) := i2.const_mul _
    have j1 : Integrable (fun s : ℝ => (-(Complex.I * a)) * ((s : ℂ) * Ew t a s)) := i1.const_mul _
    rw [integral_add (f := fun s : ℝ => Ew t a s + (-(2 * t : ℂ)) * ((s : ℂ) ^ 2 * Ew t a s))
      (j0.add j2) j1, integral_add j0 j2, integral_const_mul, integral_const_mul] at h
    exact h
  · have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
    refine (hs.mul (hasDerivAt_Ew t a s)).congr_deriv ?_
    ring

/-- `∫ s² e^{-ts²-ias} ds = G (1/2t - a²/4t²)`. -/
theorem integral_sq_Ew (t a : ℝ) (ht : 0 < t) :
    ∫ s : ℝ, (s : ℂ) ^ 2 * Ew t a s =
      ((Real.sqrt (Real.pi / t) * Real.exp (-(a ^ 2 / (4 * t))) *
        (1 / (2 * t) - a ^ 2 / (4 * t ^ 2)) : ℝ) : ℂ) := by
  have h1 := ibp1 t a ht
  have h2 := ibp2 t a ht
  rw [integral_Ew t a ht] at h1 h2
  set G : ℂ := ((Real.sqrt (Real.pi / t) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)
  set S1 := ∫ s : ℝ, (s : ℂ) * Ew t a s
  set S2 := ∫ s : ℝ, (s : ℂ) ^ 2 * Ew t a s
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have key : (4 * (t : ℂ) ^ 2) * S2 = G * (2 * t - (a : ℂ) ^ 2) := by
    linear_combination (-(2 * (t : ℂ))) * h2 + (Complex.I * a) * h1 + ((a : ℂ) ^ 2 * G) * Complex.I_sq
  have h4 : (4 * (t : ℂ) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ht')
  rw [show ((Real.sqrt (Real.pi / t) * Real.exp (-(a ^ 2 / (4 * t))) *
      (1 / (2 * t) - a ^ 2 / (4 * t ^ 2)) : ℝ) : ℂ) = G * (2 * t - (a : ℂ) ^ 2) / (4 * (t : ℂ) ^ 2) by
    simp only [G]; push_cast; field_simp; ring]
  rw [eq_div_iff h4, mul_comm]
  exact key

end YMFlow.M2.Proofs.MaxwellCone
