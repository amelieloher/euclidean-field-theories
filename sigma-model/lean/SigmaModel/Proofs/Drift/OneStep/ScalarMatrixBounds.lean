module

public import SigmaModel.Proofs.Drift.OneStep.FoldPrediction
public import SigmaModel.Proofs.Drift.MapRegularity.FiniteScalarLine
import SigmaModel.Proofs.Drift.OneStep.SquareCorrections
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# Weighted matrix bounds for folded scalar directions

L2348 and L2418. The strip input norm controls the fine matrix
in a weighted row and column norm, with a period-independent
constant after losing some of the input rate.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftMapRegularity

theorem folded_scalar_direction_entry {X : Type} [AddCommGroup X] (P : Periods X)
    {h D : ℝ} (hh : 0 < h) (hD : 0 ≤ D) {k : Lattice → ℝ}
    (hk : Summable (fun x => |k x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, k (-x) = k x) (hN : driftStripNorm k h ≤ ENNReal.ofReal D) :
    ∀ x y, |foldKernel P.lift P.proj (convKer k) x y| ≤
      foldFactor 1 (h/2) * D * Real.exp (-(h/4) * P.dist x y) := by
  let A : DriftTensors 1 Lattice := ⟨convKer k, 0, 0⟩
  let B : DriftTensors 1 Lattice := ⟨convKer 0, 0, 0⟩
  have hB : (B.fold P).entry 2 = 0 := by
    funext I w
    simp [B, DriftTensors.fold, DriftTensors.entry, convKer, foldKernel]
  have hB' : (B.fold P).K = 0 := by
    funext x y
    simp [B, DriftTensors.fold, convKer, foldKernel]
  have hNorm := (fold_two_bound P A hh rfl hk he).trans
    (mul_le_mul_of_nonneg_left hN zero_le)
  rw [← ENNReal.ofReal_mul (foldFactor_nonneg _ _)] at hNorm
  have hBound : driftTensorNorm P.dist (h/4) ((B.fold P).entry 2 - (A.fold P).entry 2) ≤
      ENNReal.ofReal (foldFactor 1 (h/2)*D) := by
    rw [tensorNorm_sub_comm, hB, sub_zero]
    exact hNorm
  intro x y
  have h := scalar_variation_entry P (by decide : 0 < 1) (B.fold P) (A.fold P)
    (by positivity : 0 ≤ h/4) (mul_nonneg (foldFactor_nonneg _ _) hD) hBound x y
  rw [hB', Pi.zero_apply, Pi.zero_apply, sub_zero] at h
  simpa only [A, DriftTensors.fold, neg_mul] using h

theorem folded_scalar_matrix_bound {X : Type} [AddCommGroup X] [Fintype X]
    (P : Periods X) {h a D : ℝ} (hh : 0 < h) (ha : a < h/4) (hD : 0 ≤ D)
    {k : Lattice → ℝ} (hk : Summable (fun x => |k x| * Real.exp (h*latticeSize x)))
    (he : ∀ x, k (-x) = k x) (hN : driftStripNorm k h ≤ ENNReal.ofReal D) :
    Bg.KernelBound P.dist a (foldKernel P.lift P.proj (convKer k))
      (foldFactor 1 (h/2) * latticeExpSum (h/4-a) * D)
      (foldFactor 1 (h/2) * latticeExpSum (h/4-a) * D) := by
  have h := quotient_kernel_bound P ha (mul_nonneg (foldFactor_nonneg _ _) hD)
    (by simpa only [neg_mul] using folded_scalar_direction_entry P hh hD hk he hN)
  dsimp only at h
  convert h using 1 <;> ring

end SigmaModel.DriftMapOneStepBounds
