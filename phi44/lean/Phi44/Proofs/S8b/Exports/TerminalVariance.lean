module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.CoerciveVariance
import Phi44.Proofs.S7.Coercive.Forms
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Terminal wave variance

The lower Hessian form gives the positive curvature required by
Brascamp–Lieb at the terminal mass in paper line 2627.
-/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped Matrix ContDiff ENNReal

private theorem exports_hessian_as_sitePartial {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ ∞ H) (z : TorusField N) (i j : TorusSite N) :
    hessian H z i j = sitePartial j (sitePartial i H) z := by
  simp only [hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd := (hH.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  change _ = fderiv ℝ (fun y => fderiv ℝ H y (Pi.single i 1)) z (Pi.single j 1)
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hH.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

/-- The finite-dimensional form bound gives a terminal wave second
moment controlled by the inverse curvature. -/
public theorem exports_terminal_wave_bound (hBL : BrascampLieb.Stmt)
    {N : ℕ} [NeZero N] {H : TorusField N → ℝ} (hH : IsRegularEnergy H)
    {c t E k : ℝ} (hc : 0 ≤ c) (hk : 0 < k) (hgap : k ≤ c * t - E)
    (hLow : ∀ φ, FormLE
      (c • (-laplacian N + t • (1 : Matrix (TorusSite N) _ ℝ)) -
        E • (1 : Matrix (TorusSite N) _ ℝ)) (hessian H φ)) (j : TorusSite N) :
    (sqNorm (gibbsLaw H) (wave j)).toReal ≤ k⁻¹ := by
  have hhess : HessianGE k H := by
    intro φ f
    have hh := hLow φ f
    have hLap : 0 ≤ c * (f ⬝ᵥ (-laplacian N *ᵥ f)) := mul_nonneg hc (coercive_laplacian_nonneg f)
    have hdot : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hK := mul_le_mul_of_nonneg_right hgap hdot
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul] at hh
    have he : k * (f ⬝ᵥ f) ≤ f ⬝ᵥ (hessian H φ *ᵥ f) := by
      nlinarith only [hh, hLap, hK]
    unfold Matrix.mulVec dotProduct at he
    simp only [Finset.mul_sum, ← mul_assoc, exports_hessian_as_sitePartial hH.1, ← pow_two] at he
    rw [Finset.sum_comm] at he
    have hr : (∑ x, ∑ y, f y * sitePartial x (sitePartial y H) φ * f x) =
        ∑ x, ∑ y, f x * sitePartial x (sitePartial y H) φ * f y := by
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hr, ← Finset.mul_sum] at he
    exact he
  have h := exports_wave_coercive_bound hBL hk (hH.1.of_le (by simp)) hhess hH.2.1 j
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (inv_nonneg.mpr hk.le))

end Phi44.Proofs
