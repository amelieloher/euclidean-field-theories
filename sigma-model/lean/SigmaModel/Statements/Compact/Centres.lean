module

public import SigmaModel.Defs.Compact.Energy

/-!
# l.cpt.centres/min, u.cpt.min-match, l.cpt.centres/local

P2:L997–1016 and L1029–1093. Existence on the moving tangent ball precedes
any use of the minimum spin. Centres on the actual and reference grids are
one simultaneous witness: exact agreement cannot follow from separate choices.
-/

@[expose] public section

open SigmaModel.Compact
open scoped ContDiff

namespace SigmaModel

/-- The local regularity constants are fixed before the chart radius. -/
def CompactMinimum.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ cstar Cstar csp : ℝ, 0 < cstar → 0 < Cstar → 0 < csp →
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ C rate : ℝ, 0 < C → 0 < rate →
    ∃ D η τ₀ : ℝ, 0 < D ∧ 0 < η ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ b : ℝ, (τ ^ 2)⁻¹ ≤ b →
    ∀ g : Grid, g.Legal → g.L = L →
    ∀ I : Incoming g n,
      IsRegularEnergy τ C rate I.U → IsScalarHessian I.U I.K →
      IsQuadratic cstar Cstar csp I.K → g.PredictionBound φ I.K cstar Cstar →
      g.CoordinateDomain (n := n) φ I.K τ ∧
      ∃ Sstar : Config g.Y n → Config g.X n,
        g.MinimumFamily φ b τ I Sstar ∧
        (∀ V ∈ chart (8 * τ), ∀ S, g.IsMinimum φ b τ I.K I.U V S → S = Sstar V) ∧
        (∀ V ∈ chart (8 * τ), ∀ x,
          ‖(Sstar V x : Amb n) - g.T φ I.K V x‖ ≤ D * τ ^ 3) ∧
        (∀ V ∈ chart (8 * τ), ∀ x,
          ‖(Sstar V x : Amb n) - g.T φ I.K V x‖ < τ / 64) ∧
        (∀ x, ContDiffOn ℝ ∞ (normalizedExtension (fun V => (Sstar V x : Amb n)))
          (ambientChart (chart (8 * τ)))) ∧
        g.CentreJetBound (8 * τ) D η Sstar 3 ∧
        ∀ (e : Sph n) x Y v,
          jet (fun V => (Sstar V x : Amb n)) (fun _ => e) ![Y] ![v] =
          jet (fun V => g.T φ I.K V x) (fun _ => e) ![Y] ![v]

/-- Comparison of minima at the same location and at signed matching patches,
including equality of lifted intervals and offsets (P2:L1055–1074). -/
def CompactMinimumMatch.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ cstar Cstar csp : ℝ, 0 < cstar → 0 < Cstar → 0 < csp →
    ∀ L : ℕ, 10 ≤ L → ∀ C rate agr : ℝ, 0 < C → 0 < rate → 0 < agr →
    ∃ D η τ₀ : ℝ, 0 < D ∧ 0 < η ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ s₀ : ℕ, ∀ b : ℝ, (τ ^ 2)⁻¹ ≤ b →
    ∀ (g g' : Grid) (I : Incoming g n) (I' : Incoming g' n),
      g.Legal → g'.Legal → g.L = L → g'.L = L →
      I.Valid φ τ C rate cstar Cstar csp agr s₀ →
      I'.Valid φ τ C rate cstar Cstar csp agr s₀ →
      g.CoordinateDomain (n := n) φ I.K τ → g'.CoordinateDomain (n := n) φ I'.K τ →
      ∀ sameGrid : Bool,
      (sameGrid = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) →
      (sameGrid = false → g.fine ≤ g'.fine ∧ g'.remainder = 0) →
      IncrementMatch sameGrid τ C agr s₀ I.U I'.U →
      ∀ (Sstar : Config g.Y n → Config g.X n)
        (Sstar' : Config g'.Y n → Config g'.X n),
        g.MinimumFamily φ b τ I Sstar → g'.MinimumFamily φ b τ I' Sstar' →
      ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ),
      ∀ (x : g.X) (x' : g'.X) (l : ℕ),
        D * (1 + |Real.log τ|) + 100 * (s₀ : ℝ) / L ≤ l →
        10 * l ≤ min g.coarse g'.coarse →
      ∀ (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y)
        (2 * l + L + 4)), m.sameGrid = sameGrid → g.MatchedSites g' x x' _ m →
        (∀ Y : neighbourhood ({g.index x} : Finset g.Y) (2 * l + L + 4),
          (Y : g.Y) ∈ ball (g.index x) l → V Y = V' (m.equiv Y)) →
        ‖(Sstar V x : Amb n) - (Sstar' V' x' : Amb n)‖ ≤ D * Real.exp (-η * l)

/-- The identical-location comparison in Step 3 needs no margin to the cut. -/
def CompactMinimumLocality.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ cstar Cstar csp : ℝ, 0 < cstar → 0 < Cstar → 0 < csp →
    ∀ L : ℕ, 10 ≤ L → ∀ C rate agr : ℝ, 0 < C → 0 < rate → 0 < agr →
    ∃ D η τ₀ : ℝ, 0 < D ∧ 0 < η ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ s₀ : ℕ, ∀ b : ℝ, (τ ^ 2)⁻¹ ≤ b →
    ∀ (g : Grid) (I : Incoming g n), g.Legal → g.L = L →
      I.Valid φ τ C rate cstar Cstar csp agr s₀ →
      g.CoordinateDomain (n := n) φ I.K τ →
    ∀ Sstar, g.MinimumFamily φ b τ I Sstar →
    ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ x l,
      D ≤ (l : ℝ) → (∀ Y, siteDist (g.index x) Y ≤ l → V Y = V' Y) →
      ‖(Sstar V x : Amb n) - (Sstar V' x : Amb n)‖ ≤ D * Real.exp (-η * l)

def CompactCentreEstimates {n : ℕ} (g : Grid) (φ : ℝ → ℝ)
    (I : Incoming g n) (b τ k δ σ D η : ℝ) (A : ℕ → ℝ) (j : ℕ)
    (Sstar S : Config g.Y n → Config g.X n) : Prop :=
  g.MinimumFamily φ b τ I Sstar ∧ g.LocalCentres τ j S ∧
  g.CentreJetBound (4 * τ) D η S 3 ∧
  (∀ m : ℕ, g.CentreJetBound (4 * τ) (A m) η S m) ∧
  ∀ V ∈ chart (4 * τ), ∀ x,
    ‖(S V x : Amb n) - (Sstar V x : Amb n)‖ ≤ Real.sqrt (k * δ) / 8 ∧
    Real.sqrt (k * δ) / 8 < σ / 2 ∧
    ‖(S V x : Amb n) - g.T φ I.K V x‖ ≤
      D * (τ ^ 2 * g.majorant η V x + g.majorant η V x ^ 2)

/-- P2:L1076–1093. Simultaneous centres on two grids, and both same-grid matches.
The size threshold for s₀ is fixed after δ, and the side bound is explicit. -/
def CompactLocalCentres.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ cstar Cstar csp agr : ℝ, 0 < cstar → 0 < Cstar → 0 < csp → 0 < agr →
    ∃ L₀ : ℕ, 1000000 < L₀ ∧ ∀ L ≥ L₀, ∀ C rate : ℝ, 0 < C → 0 < rate →
    ∃ D η τ₀ : ℝ, 0 < D ∧ 0 < η ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ k τ σ : ℝ, 0 < k → 0 < τ → τ ≤ τ₀ → 0 < σ →
    ∃ δ₀ A : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < A ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ j smin : ℕ, 0 < j ∧ 1000 * (j + L + 2) ≤ smin ∧ L ^ 2 ≤ smin ∧
      (j : ℝ) ≤ A * (1 + |Real.log δ|) ∧
      (smin : ℝ) ≤ A * (1 + |Real.log δ|) ∧
    ∃ Ader : ℕ → ℝ, (∀ m, 0 < Ader m) ∧
    ∀ s₀ ≥ smin, ∀ b : ℝ, (τ ^ 2)⁻¹ ≤ b →
    ∀ (g g' : Grid) (I : Incoming g n) (I' : Incoming g' n),
      g.Legal → g'.Legal → g.L = L → g'.L = L →
      100 * s₀ ≤ min g.coarse g'.coarse → g.coarse ≤ g'.coarse → g.fine ≤ g'.fine →
      g'.remainder = 0 → ReferenceSymmetry τ I'.U →
      I.Valid φ τ C rate cstar Cstar csp agr s₀ →
      I'.Valid φ τ C rate cstar Cstar csp agr s₀ →
      IncrementMatch false τ C agr s₀ I.U I'.U →
      ∃ Sstar S Sstar' S',
        CompactCentreEstimates g φ I b τ k δ σ D η Ader j Sstar S ∧
        CompactCentreEstimates g' φ I' b τ k δ σ D η Ader j Sstar' S' ∧
        g'.ReferenceCentres τ S' ∧
        (∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ x x' s,
          s₀ / 100 ≤ s →
          ∀ m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s,
            m.sameGrid = false → g.MatchedSites g' x x' s m →
            m.agree V V' → S V x = S' V' x') ∧
        (∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ x x' s,
          s₀ / 100 ≤ s →
          ∀ m : Match ({g.index x} : Finset g.Y) ({g.index x'} : Finset g.Y) s,
            m.sameGrid = true → g.MatchedSites g x x' s m →
            m.agree V V' → S V x = S V' x') ∧
        (∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ x x' s,
          s₀ / 100 ≤ s →
          ∀ m : Match ({g'.index x} : Finset g'.Y) ({g'.index x'} : Finset g'.Y) s,
            m.sameGrid = true → g'.MatchedSites g' x x' s m →
            m.agree V V' → S' V x = S' V' x')

end SigmaModel
