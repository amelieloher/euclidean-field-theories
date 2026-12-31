module

public import SigmaModel.Defs.Moves.Selectors
public import SigmaModel.Statements.Moves.Matching

/-! l.cpt.count, u.cpt.running (P2:L1600–1604, L1686–1706, L1762–1767). -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

noncomputable section

/-- Counts from the certificates, P2:L1684–1706, L1720, L1762–1767. The switch radius is
fixed after the radius and the drop of one move, and before the moving sets. -/
def CompactSupportedCounts.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ L : ℕ, 10 ≤ L →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ C c agr : ℝ, 0 < C → 0 < c → 0 < agr →
    ∀ d : Tests, d.Valid → d.τ ≤ τ₀ → (8 * d.T) ^ (1 / p) < d.τ / 32 →
    ∀ (s₀ kf : ℕ) (c₀ cnoise : ℝ), 0 < c₀ → 0 < cnoise →
    ∃ Dsw : ℕ, ∀ k Λ : ℕ, ∃ N A : ℕ,
    ∀ g : Grid, g.Legal → g.L = L → MoveTruncation (R := g.fine) (n := n) d →
    ∀ U : Config g.X n → ℝ, IsRegularEnergy d.τ C c U → IncrementMatch true d.τ C agr s₀ U U →
    ∀ (J : Type) [Fintype J] [DecidableEq J]
      (rules : J → MoveRule g.X g.Y g.Y g.index id n) (paths : Bool) (D : ℕ), 1 ≤ D →
      (∀ j, (rules j).moving.Nonempty ∧ (rules j).moving ⊆ ball (rules j).centre k ∧
        (rules j).patch ⊆ ball (rules j).centre D ∧
        (rules j).SpinMoves d U kf Dsw c₀ paths ∧
        g.NoiseMoves φ d (rules j) cnoise paths) →
      (∀ x, (Finset.univ.filter fun j => x ∈ (rules j).moving).card ≤ Λ) →
      RuleFamilyCounts rules
        {r | Ecut d.rate r.1 ≤ 3 * d.T ∧ ∀ Y, g.noiseChord φ r.1 r.2 Y ≤ 2 * d.ν₀}
        (g.running φ d) paths N (A * D ^ 2)

/-- Counts at the last stage, as `CompactSupportedCounts` without observations.
P2:L1684–1706, L1762–1767. -/
def CompactTerminalCounts.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ C c agr : ℝ, 0 < C → 0 < c → 0 < agr →
    ∀ d : Tests, d.Valid → (8 * d.T) ^ (1 / p) < d.τ / 32 →
    ∀ (s₀ kf : ℕ) (c₀ : ℝ), 0 < c₀ →
    ∃ Dsw : ℕ, ∀ k Λ : ℕ, ∃ N A : ℕ,
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → MoveTruncation (R := R) (n := n) d →
    ∀ U : Config (Site R R) n → ℝ, IsRegularEnergy d.τ C c U →
      IncrementMatch true d.τ C agr s₀ U U →
    ∀ (rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n) (paths : Bool) (D : ℕ),
      1 ≤ D →
      (∀ j, (rules j).moving.Nonempty ∧ (rules j).moving ⊆ ball (rules j).centre k ∧
        (rules j).patch ⊆ ball (rules j).centre D ∧
        (rules j).SpinMoves d U kf Dsw c₀ paths ∧ ∀ mark, (rules j).kind mark ≠ .noise) →
      (∀ x, (Finset.univ.filter fun j => x ∈ (rules j).moving).card ≤ Λ) →
      RuleFamilyCounts rules {r | Ecut d.rate r.1 ≤ 3 * d.T} {r | r.1 ∈ endpointRunning d}
        paths N (A * D ^ 2)

/-- Counts at the first stage, P2:L1600–1604, L1762–1767, from `CompactInitialMoveCount`,
`CompactRetestCount` and `CompactMoveGraphDegree`. -/
def CompactInitialCounts.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (kf : ℕ) (c₀ : ℝ), 0 < c₀ → ∀ k D Λ : ℕ, ∃ N M : ℕ,
    ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ rules : InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs n,
      (∀ j, (rules j).moving.Nonempty ∧ (rules j).moving ⊆ ball (rules j).centre k ∧
        (rules j).patch ⊆ ball (rules j).centre D ∧
        (rules j).Descends (fun r => torusEnergy 1 r.1) Set.univ c₀ ∧
        ∀ r mark, (r, mark) ∈ (rules j).support → ∃ y ∈ (rules j).moving,
          ∀ z ∉ ball y kf, ((rules j).map mark r).1 z = r.1 z) →
      (∀ x, (Finset.univ.filter fun j => x ∈ (rules j).moving).card ≤ Λ) →
      RuleFamilyCounts rules Set.univ Set.univ true N M

end
end SigmaModel
