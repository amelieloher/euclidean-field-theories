module

public import SigmaModel.Statements.Obs.Assembly
import SigmaModel.Proofs.Obs.Grid.GridInstances
import SigmaModel.Proofs.Obs.Fold.LaplaceForm
import SigmaModel.Proofs.Obs.FreeStep.Proof

/-!
# The class of the free tower depends on the bump only

For TiltBlockVariance (P2:L5459–5461). The constant of the covariance bounds precedes the rules,
so the class of the free forms may not be read from the rules. Every free tower over the ordinary
grid of large side which starts at the Laplacian lies in one class (Paper 1, p.obs.scalar).
-/

public section

namespace SigmaModel.TiltBlockVariance

/-- One class of forms serves every free tower over ordinary grids of large side, started at the
Laplacian. The class and the least side depend on the bump only. -/
theorem free_tower_class (φ : ℝ → ℝ) (hφ : IsBump φ) :
    ∃ (F : FormClass) (ℓ₀ : ℕ), ∀ L : ℕ, ℓ₀ ≤ L →
      ∀ (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ), κ 0 = laplaceForm →
        IsFreeTower (fun _ => ordinaryGrid φ L) κ C → ∀ i, IsForm F (κ i) := by
  obtain ⟨A, L₁, hA⟩ := GridInstances.proof φ hφ
  obtain ⟨F₀, hF₀⟩ := LaplaceForm.proof.1
  obtain ⟨F₁, hF₁⟩ := FreeStep.proof A
  obtain ⟨ℓ₁, hstep⟩ := hF₁ (F₀.join F₁)
  refine ⟨F₀.join F₁, max L₁ ℓ₁, fun L hL κ C h0 hT i => ?_⟩
  induction i with
  | zero => exact h0 ▸ hF₀.join_left
  | succ i ih =>
    rw [hT.next i]
    exact (hstep (ordinaryGrid φ L) (hA L ((le_max_left _ _).trans hL)).1
      ((le_max_right _ _).trans hL) _ _ ih (hT.cov i)).join_right

end SigmaModel.TiltBlockVariance
