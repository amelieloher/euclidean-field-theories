module

public import SigmaModel.Proofs.Drift.OneStep.ScalarPath
public import SigmaModel.Proofs.Drift.OneStep.KernelNorm
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# Comparing the affine normalizations of scalar jets

L2387–L2390, L2406–L2407 and L2418–L2422. Projecting out the affine
coefficient preserves bounds and Lipschitz estimates of the lower terms.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem affine_sub_of_moments {k k' : Lattice → ℝ}
    (hk : Summable (fun x => (x 0 : ℝ) ^ 2 * k x))
    (hk' : Summable (fun x => (x 0 : ℝ) ^ 2 * k' x)) :
    driftAffine (k - k') = driftAffine k - driftAffine k' := by
  simp only [driftAffine, Pi.sub_apply, mul_sub, hk.tsum_sub hk']
  ring

/-- Uniform Lipschitz bound for the affine-normalized lower-order scalar term. -/
theorem normalizedStrip_diff_le {h : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k k' q q' : Lattice → ℝ) (B D : ℝ), 0 ≤ B → 0 ≤ D →
        (∀ f ∈ [k, k', q, q'], Summable (fun x => |f x| * Real.exp (h * latticeSize x))) →
        (∀ f ∈ [k, k', q, q'], ∀ x, f (-x) = f x) →
        driftStripNorm q' h ≤ ENNReal.ofReal B →
        driftStripNorm k h ≤ ENNReal.ofReal B →
        driftStripNorm (k' - k) h ≤ ENNReal.ofReal D →
        driftStripNorm ((k' - driftAffine k' • q') - (k - driftAffine k • q)) h ≤
          ENNReal.ofReal (1 + C * B) * ENNReal.ofReal D +
            ENNReal.ofReal (C * B) * driftStripNorm (q' - q) h := by
  obtain ⟨C, hC, ha⟩ := affine_le_strip hh
  refine ⟨C, hC, fun k k' q q' B D hB hD hS hE hNq' hNk hNd => ?_⟩
  have hk := hS k (by simp)
  have hk' := hS k' (by simp)
  have hq := hS q (by simp)
  have hq' := hS q' (by simp)
  have he := hE k (by simp)
  have he' := hE k' (by simp)
  have heq := hE q (by simp)
  have heq' := hE q' (by simp)
  have hsd := DriftSchur.weighted_sub hk' hk
  have hed : ∀ x, (k' - k) (-x) = (k' - k) x := fun x => congrArg₂ (· - ·) (he' x) (he x)
  have hqd := DriftSchur.weighted_sub hq' hq
  have hqed : ∀ x, (q' - q) (-x) = (q' - q) x :=
    fun x => congrArg₂ (· - ·) (heq' x) (heq x)
  have h₁ := ha hB hk he hNk
  have h₂ := ha hD hsd hed hNd
  let a := driftAffine (k' - k)
  let b := driftAffine k
  have haff := affine_sub_of_moments (scalar_affine_moment hh hk' he')
    (scalar_affine_moment hh hk he)
  have heq : (k' - driftAffine k' • q') - (k - driftAffine k • q) =
      (k' - k - a • q') - b • (q' - q) := by
    funext x
    simp only [a, b, haff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  have hb :=
    normalizedStrip_le (α := b) hh (DriftSchur.weighted_sub hsd (scalar_weighted_smul hq' a))
      hqd (fun x => congrArg₂ (· - ·) (hed x) (congrArg (fun y => a * y) (heq' x))) hqed
  refine hb.trans ((add_le_add (normalizedStrip_le (α := a) hh hsd hq' hed heq') le_rfl).trans ?_)
  calc
    _ ≤ (ENNReal.ofReal D + ENNReal.ofReal (C * D) * ENNReal.ofReal B) +
          ENNReal.ofReal (C * B) * driftStripNorm (q' - q) h :=
      add_le_add (add_le_add hNd
        (mul_le_mul (ENNReal.ofReal_le_ofReal h₂) hNq' zero_le zero_le))
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h₁) zero_le)
    _ = _ := by
      congr 1
      rw [ENNReal.ofReal_mul hC.le, mul_right_comm,
        ← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one (mul_nonneg hC.le hB),
        ENNReal.ofReal_one, add_mul, one_mul]

end SigmaModel.DriftMapOneStepBounds
