module

public import SigmaModel.Proofs.Drift.OneStep.InputAlgebra

/-!
# Affine normalization of higher tensor coefficients

L2400 and L2418. Once the first scalar normalization coefficient
is bounded, its product with the leading quartic has a Lipschitz
bound in those two factors.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

theorem tensorNorm_sub_le {d m : ℕ} {X : Type} (r : X → X → ℝ) (h : ℝ)
    (A B : DriftTensor d X m) :
    driftTensorNorm r h (A-B) ≤ driftTensorNorm r h A + driftTensorNorm r h B := by
  rw [sub_eq_add_neg]
  refine (tensorNorm_add_le _ _ _ _).trans_eq ?_
  simp [driftTensorNorm,Pi.neg_apply]

theorem normalized_tensor_diff {d m : ℕ} {X : Type} (r : X → X → ℝ) (h : ℝ)
    (A A' : DriftTensor d X m) (α α' : ℝ) :
    driftTensorNorm r h (α' • A'-α • A) ≤
      ENNReal.ofReal |α'-α| * driftTensorNorm r h A +
        ENNReal.ofReal |α'| * driftTensorNorm r h (A'-A) := by
  have he : α' • A'-α • A = (α'-α) • A + α' • (A'-A) := by
    funext I w
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact (tensorNorm_add_le _ _ _ _).trans
    (add_le_add (tensorNorm_smul_le _ _ _ _) (tensorNorm_smul_le _ _ _ _))

end SigmaModel.DriftMapOneStepBounds
