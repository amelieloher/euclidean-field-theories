module

public import SigmaModel.Defs.Drift.Map
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# Scalar operations in the differentiated matching

L2387–L2390 and L2404–L2407. Scalar multiplication and subtraction in
the strip norm control the affine-normalization terms.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

/-- The strip norm satisfies the difference estimate on its weighted domain. -/
theorem stripNorm_sub_le {h : ℝ} {k k' : Lattice → ℝ} (hh : 0 < h)
    (hk : Summable (fun x => |k x| * Real.exp (h * latticeSize x)))
    (hk' : Summable (fun x => |k' x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, k (-x) = k x) (he' : ∀ x, k' (-x) = k' x) :
    driftStripNorm (k - k') h ≤ driftStripNorm k h + driftStripNorm k' h := by
  refine iSup₂_le fun p hp => ?_
  rw [DriftSchur.stripSymbol_sub hh hk hk' he he' hp]
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (le_iSup₂_of_le p hp le_rfl) (le_iSup₂_of_le p hp le_rfl)

/-- Multiplying a row scales the strip bound by the absolute scalar. -/
theorem stripNorm_smul_le {h : ℝ} (k : Lattice → ℝ) (a : ℝ) :
    driftStripNorm (a • k) h ≤ ENNReal.ofReal |a| * driftStripNorm k h := by
  refine iSup₂_le fun p hp => ?_
  have he : driftStripSymbol (a • k) p = (a : ℂ) * driftStripSymbol k p := by
    simp only [driftStripSymbol, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
      tsum_mul_left]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (le_iSup₂_of_le p hp le_rfl) zero_le

theorem scalar_weighted_smul {h : ℝ} {k : Lattice → ℝ}
    (hk : Summable (fun x => |k x| * Real.exp (h * latticeSize x))) (a : ℝ) :
    Summable (fun x => |(a • k) x| * Real.exp (h * latticeSize x)) := by
  simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc] using hk.mul_left |a|

theorem affine_smul (a : ℝ) (k : Lattice → ℝ) : driftAffine (a • k) = a * driftAffine k := by
  have he (x : Lattice) : (x 0 : ℝ) ^ 2 * (a • k) x = a * ((x 0 : ℝ) ^ 2 * k x) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [driftAffine, he, tsum_mul_left]
  ring

/-- The affine-normalized row is bounded by the unnormalized row and
one multiple of the leading Hessian bound. -/
theorem normalizedStrip_le {h α : ℝ} {k q : Lattice → ℝ} (hh : 0 < h)
    (hk : Summable (fun x => |k x| * Real.exp (h * latticeSize x)))
    (hq : Summable (fun x => |q x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, k (-x) = k x) (heq : ∀ x, q (-x) = q x) :
    driftStripNorm (k - α • q) h ≤
      driftStripNorm k h + ENNReal.ofReal |α| * driftStripNorm q h :=
  (stripNorm_sub_le hh hk (scalar_weighted_smul hq α) he (fun x => by
    simp only [Pi.smul_apply, heq])).trans
      (add_le_add le_rfl (stripNorm_smul_le q α))

end SigmaModel.DriftMapOneStepBounds
