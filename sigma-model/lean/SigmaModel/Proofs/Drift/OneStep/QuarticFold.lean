module

public import SigmaModel.Proofs.Drift.OneStep.BlockDiagonal
public import SigmaModel.Proofs.Drift.OneStep.FoldNorms
import SigmaModel.Proofs.Drift.MapFolding.SchurFold
import SigmaModel.Proofs.Drift.PlaneMap.Norms
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# Fixed-covariance quartic comparison on compatible quotients

L2383–L2385 and L2418. After folding, holding the fine precision fixed
leaves exactly a pullback of the folded quartic difference.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapOneStepBounds

/-- Input of the first correction, with the Hessian and quartic specified. -/
@[expose] def quarticInput {d : ℕ} (κ : Lattice → ℝ) (T : DriftTensor d Lattice 4) :
    DriftTensors d Lattice :=
  ⟨convKer κ, T, 0⟩

theorem folded_quartic_sub {d : ℕ} {X Y : Type}
    [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {G : ℕ → ℝ} {F : FormClass} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} (hg : g.IsRegular G) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (P : Periods X) (U : Periods Y) (hCoarse : P.IsCoarse g U)
    {h : ℝ} (hh : 0 < h) {T T' : DriftTensor d Lattice 4}
    (hT : IsDriftTensor h T) (hT' : IsDriftTensor h T')
    (hSym : ∀ I w (p : Equiv.Perm (Fin 4)),
      driftFoldTensor P (T - T') (I ∘ p) (w ∘ p) = driftFoldTensor P (T - T') I w) :
    let Q := driftAverageMatrix g P U
    (driftFiniteCorrections Q ((quarticInput κ T).fold P) 4).1 -
      (driftFiniteCorrections Q ((quarticInput κ T').fold P) 4).1 =
        driftTensorPrediction (foldKernel P.lift U.proj (g.pred C)) (driftFoldTensor P (T - T')) :=
  by
  classical
  dsimp only
  let Q := driftAverageMatrix g P U
  let weight (j : ↥g.block) := g.weight j.val
  let site (y : Y) (j : ↥g.block) := P.siteOf g U y j.val
  have hw : ∑ j, weight j = 1 := by
    rw [show (∑ j, weight j) = ∑ j : ↥g.block, g.weight j.val from rfl,
      Finset.sum_coe_sort g.block (fun j => g.weight j), FreeStep.weight_sum hg]
  have hQ : Q = (fun y x => ∑ j : ↥g.block, if site y j = x then weight j else 0) := by
    funext y x
    rw [Finset.sum_coe_sort g.block (fun j => if P.siteOf g U y j = x then g.weight j else 0)]
    rfl
  have hzero : ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ,
      ∀ w, driftFoldTensor P (0 : DriftTensor d Lattice 6) I w = A w := by
    intro I
    exact ⟨0, fun w => by simp [driftFoldTensor]⟩
  have hSub := foldTensor_sub P hh hT hT'
  have hDiag := block_quartic_sub weight hw site ((quarticInput κ T).fold P)
    ((quarticInput κ T').fold P) rfl
    (DriftPlaneMap.fold_tensor_multilinear (m := 3) P hh hT)
    (DriftPlaneMap.fold_tensor_multilinear (m := 3) P hh hT') hzero hzero (by
      intro I w p
      change (driftFoldTensor P T - driftFoldTensor P T') (I ∘ p) (w ∘ p) =
        (driftFoldTensor P T - driftFoldTensor P T') I w
      rw [← hSub]
      exact hSym I w p)
  rw [← hQ] at hDiag
  obtain ⟨hInv, hPred, _⟩ := DriftMapFold.fold_linear_step hg hκ hC P U hCoarse
  change _ = driftTensorPrediction _ (driftFoldTensor P (T - T'))
  rw [hDiag, hSub]
  congr 1
  exact (hPred.trans (congrArg (· * Qᵀ) hInv)).symm

end SigmaModel.DriftMapOneStepBounds
