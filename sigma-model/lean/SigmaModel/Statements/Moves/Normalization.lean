module

public import SigmaModel.Defs.Moves.Selectors
public import SigmaModel.Statements.Moves.Matching

/-! u.cpt.mark-mass, u.cpt.local-drop-test (P2:L1752–1760, L1815). -/

@[expose] public section

open MeasureTheory SigmaModel.Compact
open scoped ContDiff

namespace SigmaModel

noncomputable section

/-- Normalisation of the selection weights, P2:L1746–1760, one site product at a time.
The constants do not depend on the sites, the grid or the marks. -/
def CompactSelectorNormalization.Stmt : Prop :=
  ∀ mmin C : ℝ, 0 < mmin → 1 ≤ C → ∃ (M : ℝ → ℝ) (C' : ℝ), 1 ≤ C' ∧
    ContDiff ℝ ∞ M ∧
    (∀ t, max t (mmin / 2) ≤ M t) ∧ (∀ t, mmin ≤ t → M t = t) ∧
    ∀ (X Y B : Type) [Fintype X] [Fintype Y] [DecidableEq B] (block : X → B) (obs : Y → B)
      (n : ℕ) (j : MoveRule X Y B block obs n) (P : ℝ → j.State → ℝ) (b : ℝ), 1 ≤ b →
      j.IsSelector → j.WeightBounds b C → PassRatioRegular P b C →
      (j.normalised M P).ContinuousJets ∧
      ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2,
        ((j.normalised M P).ruleAt θ).Normalized ∧
        ((j.normalised M P).ruleAt θ).WeightBounds b C'

/-- The literal extended passes depend on the trial ratio only through one exponential.
P2:L1166, L1510–1512, L1815. -/
def CompactPassRatioJets.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (d : Tests), d.Valid →
    ∀ (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
      (a : ObservationMoveInput n) (b Cpass : ℝ) (k₀ : ℕ), 1 ≤ b → 1 ≤ Cpass →
      (∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, LocalPassExtension a.g.index id
        (a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M) b Cpass k₀) →
      ∀ j, PassRatioRegular
        (fun θ => (a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M).pass j) b Cpass

end
end SigmaModel
