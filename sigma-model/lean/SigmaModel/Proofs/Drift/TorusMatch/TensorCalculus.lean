module

public import SigmaModel.Statements.Drift.FormalJets
public import SigmaModel.Proofs.Drift.Ward.Jets
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Linearity of inserted derivatives for the tensor extraction, L2240 and L2302
-/

public section

namespace SigmaModel.DriftTorusMatch

variable {X : Type} [Fintype X] [DecidableEq X] {d m : ℕ}

theorem derivative_add {f g : (X → Amb d) → ℝ}
    (hf : ContDiffAt ℝ m f 0) (hg : ContDiffAt ℝ m g 0)
    (I : Fin m → X) (w : Fin m → Amb d) :
    driftDerivative (fun v => f v+g v) I w =
      driftDerivative f I w+driftDerivative g I w := by
  unfold driftDerivative
  change iteratedFDeriv ℝ m (f+g) 0 _ = _
  rw [iteratedFDeriv_add_apply hf hg]
  rfl

theorem derivative_sub {f g : (X → Amb d) → ℝ}
    (hf : ContDiffAt ℝ m f 0) (hg : ContDiffAt ℝ m g 0)
    (I : Fin m → X) (w : Fin m → Amb d) :
    driftDerivative (fun v => f v-g v) I w =
      driftDerivative f I w-driftDerivative g I w := by
  unfold driftDerivative
  change iteratedFDeriv ℝ m (f-g) 0 _ = _
  rw [iteratedFDeriv_sub_apply hf hg]
  rfl

theorem derivative_mul {f : (X → Amb d) → ℝ}
    (hf : ContDiffAt ℝ m f 0) (c : ℝ) (I : Fin m → X) (w : Fin m → Amb d) :
    driftDerivative (fun v => c*f v) I w = c*driftDerivative f I w := by
  unfold driftDerivative
  change iteratedFDeriv ℝ m (fun v => c • f v) 0 _ = _
  rw [iteratedFDeriv_const_smul_apply' hf]
  rfl

theorem derivative_const (hm : m ≠ 0) (c : ℝ) (I : Fin m → X) (w : Fin m → Amb d) :
    driftDerivative (fun _ => c) I w = 0 := by
  unfold driftDerivative
  rw [iteratedFDeriv_const_of_ne hm]
  rfl

theorem derivative_diagonal_same {f : (X → Amb d) → ℝ}
    (hf : ContDiffAt ℝ ⊤ f 0) (I : Fin m → X) (w : Fin m → Amb d) :
    driftDerivative (DriftWard.diagonalTerm (iteratedFDeriv ℝ m f 0)) I w =
      driftDerivative f I w := by
  unfold driftDerivative
  rw [DriftWard.iterated_diagonalTerm_same hf]

theorem derivative_diagonal_other {l : ℕ} (h : m ≠ l)
    (A : (X → Amb d) [×l]→L[ℝ] ℝ) (I : Fin m → X) (w : Fin m → Amb d) :
    driftDerivative (DriftWard.diagonalTerm A) I w = 0 := by
  unfold driftDerivative
  rw [DriftWard.iterated_diagonalTerm_other A h]
  rfl

end SigmaModel.DriftTorusMatch
