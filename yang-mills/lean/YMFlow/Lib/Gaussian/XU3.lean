module

public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Gaussian.XU1

/-!
# YMFlow.Lib.Gaussian.XU3

Library subject `Gaussian`: the Fourier transform of `curl* 1_p` for `p` in the plane of `e_1, e_2`, `f̂ = conj e(x) v` with
`v = (-conj h₁, conj h₀, 0, 0) ⊥ h`, and the action of `Π` and of a diagonal `G` on `v` (Statement 4.18, Step 1). Text of the M2 proof
`YMFlow.M2.Proofs.MaxwellCone` (`Step1.lean`), `private` dropped; `YMFlow.M1.Proofs.Maxwell` (`Fourier.lean`) had the same lemmas.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Gaussian

open MeasureTheory Matrix YMFlow
open scoped ComplexConjugate

theorem fourierField_curlTest_plane (x : Pt ℤ) (k : Dir → ℝ) :
    fourierField (curlTest (x, plane12)) k = star (ewave k x) • Lib.Torus.vS k := by
  rw [Lib.Torus.fourierField_curlTest, Lib.Gaussian.links_plane]
  funext i
  simp only [Fin.sum_univ_four, plaqSign, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, Lib.Torus.vS]
  fin_cases i <;> simp [ewave_add, Lib.Torus.ewave_unit_Legendre] <;> ring

theorem star_hvec_dot_vS (k : Dir → ℝ) : star (hvec k) ⬝ᵥ Lib.Torus.vS k = 0 := by
  simp only [dotProduct, Fin.sum_univ_four, Lib.Torus.vS, Pi.star_apply]
  simp
  ring

theorem star_vS_dot_hvec (k : Dir → ℝ) : star (Lib.Torus.vS k) ⬝ᵥ hvec k = 0 := by
  simp only [dotProduct, Fin.sum_univ_four, Lib.Torus.vS, Pi.star_apply]
  simp
  ring

theorem piK_mulVec_vS (k : Dir → ℝ) : piK k *ᵥ Lib.Torus.vS k = Lib.Torus.vS k := by
  unfold piK piOf projOf
  rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, star_hvec_dot_vS,
    MulOpposite.op_zero, zero_smul, smul_zero, sub_zero]

theorem star_vS_dot_piK (k : Dir → ℝ) (w : Dir → ℂ) :
    star (Lib.Torus.vS k) ⬝ᵥ (piK k *ᵥ w) = star (Lib.Torus.vS k) ⬝ᵥ w := by
  unfold piK piOf projOf
  rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, star_vS_dot_hvec]
  simp

theorem star_vS_dot_diag (k : Dir → ℝ) (G : Matrix Dir Dir ℂ)
    (hG : ∀ i j, i ≠ j → G i j = 0) :
    star (Lib.Torus.vS k) ⬝ᵥ (G *ᵥ Lib.Torus.vS k) =
      (Complex.normSq (hvec k 1) : ℂ) * G 0 0 + (Complex.normSq (hvec k 0) : ℂ) * G 1 1 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_four, Lib.Torus.vS, Pi.star_apply]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, star_zero, mul_zero, zero_mul,
    add_zero, star_neg, star_star]
  rw [hG 0 1 (by decide), hG 1 0 (by decide), Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def]
  ring

end YMFlow.Lib.Gaussian
