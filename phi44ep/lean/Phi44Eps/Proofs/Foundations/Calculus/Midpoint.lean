module

public import Phi44Eps.Statements.Foundations.FndA.Calculus
import Phi44Eps.Proofs.Foundations.Calculus.Cube
import Phi44Eps.Proofs.Foundations.Calculus.OneVariable
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# The midpoint rule on one cube

Paper `paper/phi44eps.tex`, lines 3276, 3652 and 4190. Taylor at the centre `z` gives `|f(y) - f(z) - Df(z)(y - z)| ≤ M|y - z|²/2` on the cube; the linear part has the
integral zero and `∫_Q |y - z|² dy = h⁵/4`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

open FndCalculus

private theorem abs_sub_linear_le {f : Space → ℝ} {z : Space} {h M : ℝ} (hf : ContDiff ℝ 2 f)
    (hM : ∀ y ∈ spaceCube z h, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M) {y : Space} (hy : y ∈ spaceCube z h) :
    |f y - f z - fderiv ℝ f z (y - z)| ≤ M * ‖y - z‖ ^ 2 / 2 := by
  have hl : ∀ r : ℝ, HasDerivAt (fun r : ℝ => z + r • (y - z)) (y - z) r := fun r =>
    (((hasDerivAt_id r).smul_const (y - z)).const_add z).congr_deriv (one_smul _ _)
  have hf1 : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have d1 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => f (z + r • (y - z))) (fderiv ℝ f (z + r • (y - z)) (y - z)) r := fun r =>
    ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt r (hl r)
  have d2 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => fderiv ℝ f (z + r • (y - z)) (y - z))
      (fderiv ℝ (fderiv ℝ f) (z + r • (y - z)) (y - z) (y - z)) r := fun r =>
    (((hf1 _).hasFDerivAt.comp_hasDerivAt r (hl r)).clm_apply (hasDerivAt_const r (y - z))).congr_deriv (by simp)
  have := abs_taylor_two_le d1 d2 (K := M * ‖y - z‖ ^ 2) fun r hr => by
    have hmem : z + r • (y - z) ∈ spaceCube z h := fun k => by
      have := hy k
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg hr.1]
      nlinarith [hr.2, abs_nonneg (y k - z k)]
    have h1 := (iteratedFDeriv ℝ 2 f (z + r • (y - z))).le_opNorm ![y - z, y - z]
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs] at h1
    rw [← sq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hM _ hmem) (sq_nonneg _))
  simpa using this

/-- The midpoint rule on one cube (lines 3276, 3652). -/
theorem midpointRule : MidpointRule.Stmt := by
  intro f z h M hh hf hM
  have hc : ∀ g : Space → ℝ, Continuous g → IntegrableOn g (spaceCube z h) := fun g hg =>
    hg.continuousOn.integrableOn_compact (isCompact_spaceCube z h)
  have i1 := hc f hf.continuous
  have i2 := hc (fun _ => f z) continuous_const
  have i3 := hc (fun y => fderiv ℝ f z (y - z)) (by fun_prop)
  have i4 : IntegrableOn (fun y => f y - f z) (spaceCube z h) := i1.sub i2
  have e : (∫ y in spaceCube z h, f y) - h ^ 3 * f z = ∫ y in spaceCube z h, (f y - f z - fderiv ℝ f z (y - z)) := by
    rw [integral_sub i4 i3, integral_sub i1 i2, integral_cube_linear z hh, setIntegral_const, volume_real_cube z hh, smul_eq_mul, sub_zero]
  rw [e]
  calc |∫ y in spaceCube z h, (f y - f z - fderiv ℝ f z (y - z))|
      ≤ ∫ y in spaceCube z h, |f y - f z - fderiv ℝ f z (y - z)| := abs_integral_le_integral_abs
    _ ≤ ∫ y in spaceCube z h, M / 2 * ‖y - z‖ ^ 2 :=
        setIntegral_mono_on (i4.sub i3).abs (hc _ (by fun_prop)) (isClosed_spaceCube z h).measurableSet fun y hy =>
          (abs_sub_linear_le hf hM hy).trans_eq (by ring)
    _ = M * h ^ 5 / 8 := by
        rw [integral_const_mul, integral_cube_norm_sq z hh]
        ring

end Phi44Eps.Proofs
