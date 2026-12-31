module

public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S1314.Analytic.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The scalar response normalization at fixed radius

The identity (e.identities) and the upper bound in (S4) control the
normalization error in paper line 4971.
-/

open MeasureTheory

namespace Phi44.Proofs

private theorem ou_dispersion_le_sq (p : Fin 4 → ℝ) :
    omegaSymbol p ≤ ∑ k, p k ^ 2 := by
  apply Finset.sum_le_sum
  intro k _
  have hs := Real.abs_sin_le_abs (x := p k / 2)
  have hsq := sq_le_sq.mpr hs
  rw [show p k = 2 * (p k / 2) by ring, Real.cos_two_mul] at ⊢
  nlinarith only [hsq, Real.sin_sq_add_cos_sq (p k / 2)]

private theorem ou_torus_dispersion_le_momNorm_sq {L : ℕ} [NeZero L]
    (j : TorusSite L) : omegaSymbol (torusMomentum j) ≤ momNorm j ^ 2 := by
  have hcos (k : Fin 4) :
      Real.cos (torusMomentumBZ j k) = Real.cos (torusMomentum j k) := by
    simpa only [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] using
      congrArg Complex.re (exp_I_torusMomentumBZ_eq j k)
  have he : omegaSymbol (torusMomentumBZ j) = omegaSymbol (torusMomentum j) := by
    simp only [omegaSymbol, hcos]
  rw [← he, momNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact ou_dispersion_le_sq (torusMomentumBZ j)

/-- The estimate in (S4), with its finite-volume remainder, bounds the
difference between the response ratio and one. -/
public theorem ou_response_ratio_sub_one_le {L : ℕ} [NeZero L]
    (hId : ResponseIdentities.Stmt) (mass g : ℝ) (hg : 0 < g)
    (j : TorusSite L) (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ)
    (G : ℝ → TorusField L → TorusSite L → ℂ)
    (hF : IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) A Z G)
    {r C δ : ℝ} (hr : 0 < r)
    (hα : 1 ≤ responseCoeff (torusGibbs L mass g) (wave j) (Z r))
    (hS4 : ((sqNorm (torusGibbs L mass g) (wave j)).toReal)⁻¹ ≤
      C * (omegaSymbol (torusMomentum j) + δ)) (hC : 0 ≤ C) :
    |r ^ 2 * A r / responseCoeff (torusGibbs L mass g) (wave j) (Z r) - 1| ≤
      C * r ^ 2 * (momNorm j ^ 2 + δ) := by
  let α := responseCoeff (torusGibbs L mass g) (wave j) (Z r)
  let n := ((sqNorm (torusGibbs L mass g) (wave j)).toReal)⁻¹
  have hn : 0 ≤ n := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hαpos : 0 < α := zero_lt_one.trans_le hα
  have hA : A r = n + (r ^ 2)⁻¹ * α := (hId L mass g hg j A Z G hF r hr).2.2.2.1
  have he : r ^ 2 * A r / α - 1 = r ^ 2 * n / α := by
    rw [hA]
    field_simp [hr.ne', hαpos.ne']
    ring
  change |r ^ 2 * A r / α - 1| ≤ _
  rw [he, abs_of_nonneg (by positivity)]
  calc
    _ ≤ r ^ 2 * n := div_le_self (mul_nonneg (sq_nonneg r) hn) hα
    _ ≤ r ^ 2 * (C * (omegaSymbol (torusMomentum j) + δ)) :=
      mul_le_mul_of_nonneg_left hS4 (sq_nonneg r)
    _ ≤ _ := by
      rw [mul_comm C (r ^ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_left (ou_torus_dispersion_le_momNorm_sq j) δ) hC)
        (sq_nonneg r)

end Phi44.Proofs
