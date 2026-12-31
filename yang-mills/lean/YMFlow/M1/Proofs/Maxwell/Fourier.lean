module

public import YMFlow.M1.Proofs.Maxwell.Ibp
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Lib.Gaussian.Gaussian01
import YMFlow.Lib.Gaussian.XU1
import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Gaussian.XU3

/-!
# Step 1 of Statement 4.18: the Fourier integral (note:991-996)

`curl* 1_p = Σ_s ±1_{p_s}` (`curlTest_apply`); its Fourier transform is `Σ_s ±conj e(p_s) δ_{i_s}`, so the
covariance `curlCov (covKernel C) p p'` is the Fourier pairing (`curlCov_eq_fourierPair`). For `p` in the plane
of `e_1, e_2`, `f̂ = conj e(x) v`, `v = (-conj h₁, conj h₀, 0, 0) ⊥ h`, and for a diagonal `G`
`f̂* ΠGΠ ĝ = e^{-iRk₃} (|h₁|² G₀₀ + |h₀|² G₁₁)` (`integrand_eq`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate

namespace YMFlow.M1.Maxwell

open YMFlow

/-! ## The plaquettes in the plane of `e_1, e_2` -/

theorem star_ewave_mul (k : Dir → ℝ) (x : Pt ℤ) (R : ℤ) :
    ewave k x * star (ewave k (x + R • unit 3)) = Lib.Gaussian.wave (-(R : ℝ)) (k 3) := by
  rw [ewave_add, star_mul', ← mul_assoc, Complex.star_def, Complex.mul_conj', norm_ewave,
    Complex.ofReal_one, one_pow, one_mul]
  unfold ewave kdot Lib.Gaussian.wave unit
  rw [← Complex.exp_conj]
  congr 1
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Int.cast_ite, Int.cast_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [Complex.conj_ofReal]
  ring

/-- **The integrand** of `⟨curl*1_p, ΠGΠ curl*1_{p+Re_4}⟩` for a diagonal `G`. -/
theorem integrand_eq (x : Pt ℤ) (R : ℤ) (k : Dir → ℝ) (G : Matrix Dir Dir ℂ)
    (hG : ∀ i j, i ≠ j → G i j = 0) :
    star (fourierField (curlTest (x, plane12)) k) ⬝ᵥ
      ((piK k * G * piK k) *ᵥ fourierField (curlTest (x + R • unit 3, plane12)) k) =
      Lib.Gaussian.wave (-(R : ℝ)) (k 3) *
        ((Complex.normSq (hvec k 1) : ℂ) * G 0 0 + (Complex.normSq (hvec k 0) : ℂ) * G 1 1) := by
  rw [Lib.Gaussian.fourierField_curlTest_plane, Lib.Gaussian.fourierField_curlTest_plane, star_smul, mulVec_smul,
    smul_dotProduct, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, Lib.Gaussian.piK_mulVec_vS,
    Lib.Gaussian.star_vS_dot_piK, Lib.Gaussian.star_vS_dot_diag k G hG, star_star, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    star_ewave_mul]

end YMFlow.M1.Maxwell
