module

public import SigmaModel.Proofs.Drift.FiniteSide.FreeFold
public import SigmaModel.Proofs.Drift.FiniteSide.Grid
public import SigmaModel.Proofs.Drift.FiniteSide.Symbol
import SigmaModel.Proofs.Model.Free.FreeInverse
import SigmaModel.Proofs.Obs.Fold.LaplaceForm

/-!
# The plane forms at a fixed observation side for `DriftFiniteSide`

The kinetic response in L2664 uses the plane form at each level and its
periodization. The form class may vary with the level.
-/

public section

namespace SigmaModel.DriftFiniteSide

theorem exists_level_form (hCov : Covariance.Stmt) {φ : ℝ → ℝ} (hφ : IsBump φ)
    {L : ℕ} [NeZero L] (hL : 8 ≤ L) (j : ℕ) :
    ∃ F : FormClass, ∃ κ : Lattice → ℝ, IsForm F κ ∧
      ∀ (w : ℕ) [NeZero w], freeKernel φ L w j =
        foldKernel (Periods.square w w).lift (Periods.square w w).proj (convKer κ) := by
  obtain ⟨A, hg⟩ := ordinary_grid_regular hφ hL
  induction j with
  | zero =>
    obtain ⟨F, hF⟩ := LaplaceForm.proof.1
    exact ⟨F, laplaceForm, hF, fun w _ => (ObsFold.fold_laplace w).symm⟩
  | succ j ih =>
    obtain ⟨F, κ, hκ, hfold⟩ := ih
    obtain ⟨_, _, _, _, h⟩ := hCov A F L
    obtain ⟨_, C, hC, _⟩ := h (ordinaryGrid φ L) hg rfl κ hκ
    obtain ⟨F', hF'⟩ := exists_next_form hg hL hκ hC
    refine ⟨F', (ordinaryGrid φ L).nextForm C, hF', fun w _ => ?_⟩
    have hw : 1 ≤ w := NeZero.pos w
    rw [(FreeInverse.proof φ hφ L hL w hw j).2.2.2.2, hfold (L * w)]
    exact freeStep_fold φ L w hg hκ hC

end SigmaModel.DriftFiniteSide
