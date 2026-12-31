module

public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Aliases
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Gaussian.XU1
import YMFlow.Lib.Gaussian.XU3

/-!
# Step 1 of l.maxwell: the Fourier integral (06:514)

`curl* 1_p = Σ_s ±1_{p_s}`; its Fourier transform is a finite sum, so the covariance
`curlCov (covKernel C) p p'` is the Fourier pairing (`curlCov_eq_fourierPair`). For `p` in the plane of
`e_1, e_2`, `f̂ = conj e(y) v` with `v ⊥ h`, and for a diagonal `G` the integrand of
`⟨curl*1_p, ΠGΠ curl*1_{p+x}⟩` is `conj e^{ik·x} (|h₁|² G₀₀ + |h₀|² G₁₁)` (`integrand_eq`).
Copied from M1 `Maxwell/Fourier.lean` and `Maxwell/Step1.lean` (there for `x = Re₄`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate

namespace YMFlow.M2.Proofs.MaxwellCone

open YMFlow

/-- The integrand of the pairing of two curl test fields is integrable. -/
theorem integrableOn_pair (C : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hC : ∀ i j, IntegrableOn (fun k => C k i j) kbox) (p p' : Plaq ℤ) :
    IntegrableOn (fun k => star (fourierField (curlTest p) k) ⬝ᵥ (C k *ᵥ fourierField (curlTest p') k))
      kbox := by
  simp_rw [Lib.Torus.star_fourier_dot]
  exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ =>
    Lib.Torus.integrable_term C hC _ _ _ _ _

/-! ## The plaquettes in the plane of `e_1, e_2` -/

private lemma star_ewave_mul (k : Dir → ℝ) (y x : Pt ℤ) :
    ewave k y * star (ewave k (y + x)) = star (ewave k x) := by
  rw [ewave_add, star_mul', ← mul_assoc, Complex.star_def, Complex.mul_conj', norm_ewave,
    Complex.ofReal_one, one_pow, one_mul]

/-- **The integrand** of `⟨curl*1_p, ΠGΠ curl*1_{p+x}⟩` for a diagonal `G`. -/
theorem integrand_eq (y x : Pt ℤ) (k : Dir → ℝ) (G : Matrix Dir Dir ℂ)
    (hG : ∀ i j, i ≠ j → G i j = 0) :
    star (fourierField (curlTest (y, plane12)) k) ⬝ᵥ
      ((piK k * G * piK k) *ᵥ fourierField (curlTest (y + x, plane12)) k) =
      ((Complex.normSq (hvec k 1) : ℂ) * G 0 0 + (Complex.normSq (hvec k 0) : ℂ) * G 1 1) *
        star (ewave k x) := by
  rw [Lib.Gaussian.fourierField_curlTest_plane, Lib.Gaussian.fourierField_curlTest_plane, star_smul, mulVec_smul,
    smul_dotProduct, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, Lib.Gaussian.piK_mulVec_vS,
    Lib.Gaussian.star_vS_dot_piK, Lib.Gaussian.star_vS_dot_diag k G hG, star_star, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    star_ewave_mul, mul_comm]

/-- `|h_i|² = ȟ_i²` at real momenta. -/
theorem normSq_hvec (k : Dir → ℝ) (i : Dir) :
    (Complex.normSq (hvec k i) : ℂ) = hcheck (realK k) i ^ 2 := by
  have e1 : Complex.normSq (hvec k i) = 2 - 2 * Real.cos (k i) := by
    unfold hvec
    rw [show Complex.I * (k i : ℂ) = (k i : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show (Real.cos (k i) : ℂ) + (Real.sin (k i) : ℂ) * Complex.I - 1 =
      ⟨Real.cos (k i) - 1, Real.sin (k i)⟩ by
        apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]]
    rw [Complex.normSq_mk]
    nlinarith [Real.sin_sq_add_cos_sq (k i)]
  have e2 : hcheck (realK k) i ^ 2 = 2 - 2 * Complex.cos (realK k i) := by
    unfold hcheck
    have h1 := Complex.cos_two_mul (realK k i / 2)
    have h2 := Complex.sin_sq_add_cos_sq (realK k i / 2)
    rw [show 2 * (realK k i / 2) = realK k i by ring] at h1
    linear_combination 4 * h2 + 2 * h1
  rw [e1, e2]
  simp [realK]

end YMFlow.M2.Proofs.MaxwellCone
