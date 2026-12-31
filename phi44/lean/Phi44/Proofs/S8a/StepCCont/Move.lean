module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8a.StepC.MassProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The fitted stiffness and mass in the averaged Hessian expansion

These identities use the stiffness-independent totals of Lemma 8.3 and
the definition of the fitted mass (paper lines 2084–2094).
-/

open Matrix Finset

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {θ t ν ν' r r' g' u w : ℝ} {H E : TorusField N → ℝ}
variable {F S : Matrix (TorusSite N) (TorusSite N) ℝ}

/-- The exact correction terms at the new stiffness. -/
public theorem stepCCont_B_fitted
    (hB : coordB b m N t H ν = u • refInvDerivT b m N ν t + F - w • S +
      refAvgHessian b m N ν t E) :
    coordB b m N t H ν' - u • refInvDerivT b m N ν' t =
      F - w • S + refAvgHessian b m N ν t E +
        (refAvgHessian b m N ν' t H - refAvgHessian b m N ν t H) -
        ((refCov b m N ν' t)⁻¹ - (refCov b m N ν t)⁻¹) -
        u • (refInvDerivT b m N ν' t - refInvDerivT b m N ν t) := by
  apply stepC_move_mass_projection
  rw [hB]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- At the level of totals the change of stiffness contributes only the
change in the averaged Hessian. -/
public theorem stepCCont_fitted_mass_identity
    (hc : IsCoords b m N θ t H ν' r' g')
    (hC : matrixTotal (refCov b m N ν' t)⁻¹ = matrixTotal (refCov b m N ν t)⁻¹)
    (hT : matrixTotal (refInvDerivT b m N ν' t) = matrixTotal (refInvDerivT b m N ν t))
    (hB : coordB b m N t H ν = u • refInvDerivT b m N ν t + F - w • S +
      refAvgHessian b m N ν t E)
    (hF : matrixTotal F = 0) :
    (ν' * r' - u) * matrixTotal (refInvDerivT b m N ν' t) =
      -w * matrixTotal S + matrixTotal (refAvgHessian b m N ν t E) +
        matrixTotal (refAvgHessian b m N ν' t H - refAvgHessian b m N ν t H) := by
  have hr := hc.2.2.2.2.2.1
  have h := stepC_move_mass_total (H := H) (u := u) hC hT
  rw [hB] at h
  simp only [matrixTotal, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  change matrixTotal (coordB b m N t H ν') - u * matrixTotal (refInvDerivT b m N ν' t) =
    u * matrixTotal (refInvDerivT b m N ν t) + matrixTotal F - w * matrixTotal S +
      matrixTotal (refAvgHessian b m N ν t E) - u * matrixTotal (refInvDerivT b m N ν t) +
      (matrixTotal (refAvgHessian b m N ν' t H) - matrixTotal (refAvgHessian b m N ν t H)) at h
  rw [← hr, hF, add_zero, ← sub_mul] at h
  have hdiff : matrixTotal (refAvgHessian b m N ν' t H - refAvgHessian b m N ν t H) =
      matrixTotal (refAvgHessian b m N ν' t H) - matrixTotal (refAvgHessian b m N ν t H) := by
    simp only [matrixTotal, Matrix.sub_apply, sum_sub_distrib]
  rw [hdiff]
  linarith only [h]

/-- Divide the scalar mass relation by the positive fitted stiffness and
the reference mass total. -/
public theorem stepCCont_mass_error {B d e : ℝ}
    (hν' : 1 / 2 ≤ ν') (hd : 1 / 9 ≤ d) (hB : 0 ≤ B)
    (h : |(ν' * r' - B * ν * r) * d| ≤ e) :
    |r' - B * r| ≤ 18 * e + 2 * B * (|ν' - ν| * |r|) := by
  have hd0 : 0 ≤ d := by linarith only [hd]
  rw [abs_mul, abs_of_nonneg hd0] at h
  have he : |ν' * r' - B * ν * r| ≤ 9 * e := by
    nlinarith only [h, mul_nonneg (abs_nonneg (ν' * r' - B * ν * r))
      (show 0 ≤ d - 1 / 9 by linarith only [hd])]
  have hh : ν' * |r' - B * r| ≤ 9 * e + B * (|ν' - ν| * |r|) := by
    rw [show ν' * |r' - B * r| = |ν' * (r' - B * r)| by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ ν' by linarith only [hν'])]]
    rw [show ν' * (r' - B * r) = (ν' * r' - B * ν * r) - B * ((ν' - ν) * r) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg hB, abs_mul]
    exact add_le_add_left he _
  nlinarith only [hh, mul_nonneg (abs_nonneg (r' - B * r))
    (show 0 ≤ ν' - 1 / 2 by linarith only [hν'])]

end Phi44.Proofs
