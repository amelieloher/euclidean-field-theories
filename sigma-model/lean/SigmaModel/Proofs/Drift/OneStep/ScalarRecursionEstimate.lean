module

public import SigmaModel.Proofs.Drift.OneStep.NormalizedScalar
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# Scalar coefficient estimates after affine normalization

L2387–L2390 and L2406–L2420. The derivative of the Schur map has
zero affine moment. The lower terms alone determine the
normalizing scalar, so their constants remain uniform in the
coefficient on the current diagonal.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem affine_coefficient_identification {h : ℝ} (hh : 0 < h)
    {D R k q : Lattice → ℝ} {a : ℝ}
    (hS : ∀ f ∈ [D, R, k, q], Summable (fun x => |f x| * Real.exp (h * latticeSize x)))
    (hE : ∀ f ∈ [D, R, k, q], ∀ x, f (-x) = f x)
    (hD : driftAffine D = 0) (hk : driftAffine k = 0) (hq : driftAffine q = 1)
    (he : k = D + R - a • q) : a = driftAffine R := by
  have hs (f : Lattice → ℝ) (hf : f ∈ [D, R, k, q]) :=
    scalar_affine_moment hh (hS f hf) (hE f hf)
  have h₁ := hs D (by simp)
  have h₂ := hs R (by simp)
  have h₃ : Summable (fun x => (x 0 : ℝ) ^ 2 * (D + R) x) := by
    simpa only [Pi.add_apply, mul_add] using h₁.add h₂
  have h₄ : Summable (fun x => (x 0 : ℝ) ^ 2 * (a • q) x) := by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm] using (hs q (by simp)).mul_left a
  have h := congrArg driftAffine he
  rw [affine_sub_of_moments h₃ h₄, affine_add h₁ h₂, affine_smul, hD, hk, hq] at h
  linarith

/-- The upper bound for a normalized scalar coefficient. -/
theorem scalar_recursion_upper {h : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D R q k : Lattice → ℝ) (B : ℝ) (N : ℝ≥0∞), 0 < B →
      (∀ f ∈ [D, R, q, k], Summable (fun x => |f x| * Real.exp (h * latticeSize x))) →
      (∀ f ∈ [D, R, q, k], ∀ x, f (-x) = f x) →
      driftStripNorm D h ≤ ENNReal.ofReal (1 / 4) * N →
      driftStripNorm R h ≤ ENNReal.ofReal B →
      driftStripNorm q h ≤ ENNReal.ofReal B →
      k = D + R - driftAffine R • q →
      driftStripNorm k h ≤ ENNReal.ofReal (1 / 4) * N +
        ENNReal.ofReal (B + C * B ^ 2) := by
  obtain ⟨C, hC, ha⟩ := affine_le_strip hh
  refine ⟨C, hC, fun D R q k B N hB hs he hD hR hq hk => ?_⟩
  have h₁ := hs D (by simp)
  have h₂ := hs R (by simp)
  have h₃ := hs q (by simp)
  have hE₁ := he D (by simp)
  have hE₂ := he R (by simp)
  have hE₃ := he q (by simp)
  let a := driftAffine R
  have hAffine := ha hB.le h₂ hE₂ hR
  rw [hk, show D + R - a • q = D + (R - a • q) by abel]
  have hb := stripNorm_add_le hh h₁ (DriftSchur.weighted_sub h₂ (scalar_weighted_smul h₃ a))
    hE₁ (fun x => congrArg₂ (· - ·) (hE₂ x) (congrArg (a * ·) (hE₃ x)))
  exact hb.trans (add_le_add hD ((normalizedStrip_le (α := a) hh h₂ h₃ hE₂ hE₃).trans
    (by
      rw [ENNReal.ofReal_add hB.le (by positivity), pow_two, ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_mul hB.le, ← mul_assoc, ← ENNReal.ofReal_mul hC.le]
      exact add_le_add hR (mul_le_mul (ENNReal.ofReal_le_ofReal hAffine) hq zero_le zero_le))))

end SigmaModel.DriftMapOneStepBounds
