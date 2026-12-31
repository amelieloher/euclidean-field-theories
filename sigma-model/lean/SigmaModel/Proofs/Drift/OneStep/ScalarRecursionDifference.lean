module

public import SigmaModel.Proofs.Drift.OneStep.NormalizedScalar
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# The consecutive normalized scalar comparison

L2418–L2420. The Schur diagonal is compared at common base
precision. The remaining affine-normalized error costs only
preceding input distances.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

/-- Combining the diagonal comparison and Lipschitz lower terms yields
the normalized scalar difference estimate with the same diagonal factor. -/
theorem scalar_recursion_difference {h : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D D' R R' q q' k k' : Lattice → ℝ) (B A S : ℝ) (N : ℝ≥0∞),
      0 < B → 0 ≤ A → 0 ≤ S →
      (∀ f ∈ [D, D', R, R', q, q', k, k'],
        Summable (fun x => |f x| * Real.exp (h * latticeSize x))) →
      (∀ f ∈ [D, D', R, R', q, q', k, k'], ∀ x, f (-x) = f x) →
      driftStripNorm (D' - D) h ≤ ENNReal.ofReal (1 / 4) * N + ENNReal.ofReal (A * S) →
      driftStripNorm R h ≤ ENNReal.ofReal B →
      driftStripNorm q' h ≤ ENNReal.ofReal B →
      driftStripNorm (q' - q) h ≤ ENNReal.ofReal S →
      driftStripNorm (R' - R) h ≤ ENNReal.ofReal (A * S) →
      k = D + R - driftAffine R • q →
      k' = D' + R' - driftAffine R' • q' →
      driftStripNorm (k' - k) h ≤ ENNReal.ofReal (1 / 4) * N +
        ENNReal.ofReal ((A + (1 + C * B) * A + C * B) * S) := by
  obtain ⟨C, hC, hNorm⟩ := normalizedStrip_diff_le hh
  refine ⟨C, hC, fun D D' R R' q q' k k' B A S N hB hA hS hs he hD hR hq hqd hRd hk hk' => ?_⟩
  have hsub := hNorm R R' q q' B (A * S) hB.le (mul_nonneg hA hS)
    (fun f hf => hs f (by simp_all only [List.mem_cons, List.not_mem_nil, or_false]; tauto))
    (fun f hf => he f (by
      simp_all only [List.mem_cons, List.not_mem_nil, or_false]; tauto)) hq hR hRd
  let W := (R' - driftAffine R' • q') - (R - driftAffine R • q)
  have hW : Summable (fun x => |W x| * Real.exp (h * latticeSize x)) :=
    DriftSchur.weighted_sub
      (DriftSchur.weighted_sub (hs R' (by simp)) (scalar_weighted_smul (hs q' (by simp)) _))
      (DriftSchur.weighted_sub (hs R (by simp)) (scalar_weighted_smul (hs q (by simp)) _))
  have heW : ∀ x, W (-x) = W x := by
    intro x
    simp only [W, Pi.sub_apply, Pi.smul_apply, he R' (by simp) x, he R (by simp) x,
      he q' (by simp) x, he q (by simp) x]
  have heD : ∀ x, (D' - D) (-x) = (D' - D) x :=
    fun x => congrArg₂ (· - ·) (he D' (by simp) x) (he D (by simp) x)
  rw [hk, hk', show D' + R' - driftAffine R' • q' - (D + R - driftAffine R • q) =
    (D' - D) + W by dsimp [W]; abel]
  refine (stripNorm_add_le hh (DriftSchur.weighted_sub (hs D' (by simp)) (hs D (by simp)))
    hW heD heW).trans ((add_le_add hD (hsub.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hqd zero_le)))).trans ?_)
  rw [add_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + C * B),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * B),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add le_rfl ?_
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

end SigmaModel.DriftMapOneStepBounds
