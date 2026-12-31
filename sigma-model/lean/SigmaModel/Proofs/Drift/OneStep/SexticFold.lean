module

public import SigmaModel.Proofs.Drift.OneStep.QuarticFold
import SigmaModel.Proofs.Drift.MapFolding.SchurFold
import SigmaModel.Proofs.Drift.PlaneMap.Norms
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# Fixed-covariance sextic comparison on compatible quotients

L2392–L2396 and L2418. At a common covariance and quartic input the
variance is common, leaving only the predicted sextic difference.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapOneStepBounds

/-- Input of the second correction with its scalar, quartic and sextic specified. -/
@[expose] def sexticInput {d : ℕ} (κ : Lattice → ℝ) (F : DriftTensor d Lattice 4)
    (G : DriftTensor d Lattice 6) : DriftTensors d Lattice :=
  ⟨convKer κ, F, G⟩

theorem folded_sextic_sub {d : ℕ} {X Y : Type}
    [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {G : ℕ → ℝ} {F : FormClass} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} (hg : g.IsRegular G) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (P : Periods X) (U : Periods Y) (hCoarse : P.IsCoarse g U)
    {h : ℝ} (hh : 0 < h) {T₄ : DriftTensor d Lattice 4} {T T' : DriftTensor d Lattice 6}
    (hT₄ : IsDriftTensor h T₄) (hT : IsDriftTensor h T) (hT' : IsDriftTensor h T')
    (hSym : ∀ I w (p : Equiv.Perm (Fin 6)),
      driftFoldTensor P (T - T') (I ∘ p) (w ∘ p) = driftFoldTensor P (T - T') I w) :
    let Q := driftAverageMatrix g P U
    (driftFiniteCorrections Q ((sexticInput κ T₄ T).fold P) 6).2 -
      (driftFiniteCorrections Q ((sexticInput κ T₄ T').fold P) 6).2 =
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
  have hSub := foldTensor_sub P hh hT hT'
  have h₄ := DriftPlaneMap.fold_tensor_multilinear (m := 3) P hh hT₄
  have hDiag := block_sextic_sub weight hw site ((sexticInput κ T₄ T).fold P)
    ((sexticInput κ T₄ T').fold P) rfl rfl h₄ h₄
    (DriftPlaneMap.fold_tensor_multilinear (m := 5) P hh hT)
    (DriftPlaneMap.fold_tensor_multilinear (m := 5) P hh hT') (by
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
