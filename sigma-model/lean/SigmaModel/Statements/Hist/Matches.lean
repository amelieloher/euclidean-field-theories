module

public import SigmaModel.Statements.Hist.Data

/-!
# x.hist.join: matched rules (P2:L1463, L1769, L2139–2150, L2176)

The matches of p.cpt.moves are asked label by label, about the stencil of one pass. The
histories need one correspondence of all labels in the inner half of a match of arbitrary
sets.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ContDiff

namespace SigmaModel

/-- x.hist.join/patch: a match of graph neighbourhoods restricts to a match about any set
in the inner half, at a radius which keeps the neighbourhood inside (P2:L1769, L2139). -/
def HistoryPatchMatch.Stmt : Prop :=
  ∀ (R R' : ℕ) [NeZero R] [NeZero R'] (A : Finset (Site R R)) (A' : Finset (Site R' R'))
    (l : ℕ) (m : Match A A' l) (F : Finset (Site R R)) (s : ℕ),
    F ⊆ Compact.neighbourhood A (l / 2) → l / 2 + s ≤ l →
    ∃ (F' : Finset (Site R' R')) (m' : Match F F' s),
      F' ⊆ Compact.neighbourhood A' (l / 2) ∧
      m'.sameGrid = m.sameGrid ∧ m'.sign = m.sign ∧ m'.shift = m.shift ∧
      Compact.neighbourhood F s ⊆ Compact.neighbourhood A l ∧
      Compact.neighbourhood F' s ⊆ Compact.neighbourhood A' l ∧
      ∀ (x : Compact.neighbourhood F s) (h : x.val ∈ Compact.neighbourhood A l),
        (m'.equiv x).val = (m.equiv ⟨x.val, h⟩).val

/-- P2:L1769, L2139-2150, L2176. The centres agree at margin s₀ (CompactLocalCentres). The
paths are the identity outside the moving sets (`PathMaps`): the matches of p.cpt.moves
compare them only near the label. -/
def HistoryObservationMatch.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ t : Tests, t.Valid →
  ∀ (cτ : PassProfile (t.τ / 4) (t.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)) (L j₀ M : ℕ),
    10 ≤ L → ∀ C C₁ c₁ C₂ c₂ : ℝ, 0 < C → 0 < C₁ → 0 < c₁ → 0 < C₂ → 0 < c₂ →
  ∃ K : ℕ, 1 ≤ K ∧ ∀ (s₀ k D : ℕ) (b θ B : ℝ), 1 ≤ b → 1 / 2 ≤ θ → θ ≤ 2 → 1 ≤ B →
  ∀ a a' : ObservationMoveInput n,
    LiteralInput a φ t L j₀ M C C₁ c₁ C₂ c₂ → LiteralInput a' φ t L j₀ M C C₁ c₁ C₂ c₂ →
    K * (s₀ + 1) ≤ a.g.coarse → K * (s₀ + 1) ≤ a'.g.coarse →
  ∀ same : Bool,
    (∀ V ∈ chart (4 * t.τ), ∀ V' ∈ chart (4 * t.τ), ∀ x x' s, s₀ ≤ s →
      ∀ m : Match ({a.g.index x} : Finset a.g.Y) ({a'.g.index x'} : Finset a'.g.Y) s,
        m.sameGrid = same → a.g.MatchedSites a'.g x x' s m → m.agree V V' →
        a.S V x = a'.S V' x') →
  ∀ (rules : a.Rules) (rules' : a'.Rules),
    RuleFamily (a.g.movePassData φ t cτ cm b θ a.A a.S a.j₀ a.M) (a.g.running φ t)
      b B k D rules →
    RuleFamily (a'.g.movePassData φ t cτ cm b θ a'.A a'.S a'.j₀ a'.M) (a'.g.running φ t)
      b B k D rules' →
    (decide (4 ≤ n) = true →
      (∀ j, (rules j).PathMaps B) ∧ ∀ j, (rules' j).PathMaps B) →
    a.Matches a' φ t cτ cm b θ D (decide (4 ≤ n)) same rules rules' →
  ∀ (E : PathEquivs rules) (E' : PathEquivs rules') (budget cap budget' cap' : ℕ),
  ∀ (A : Finset a.g.Y) (A' : Finset a'.g.Y) (l : ℕ), A.Nonempty → K * (D + s₀ + 1) ≤ l →
  ∀ m : Match A A' l, m.sameGrid = same →
  ∀ p : RulePatchMap a.g.index id a'.g.index id m, p.GridOffsets →
    Nonempty (MatchedRules (observationData a φ t cm b rules E budget cap)
      (observationData a' φ t cm b rules' E' budget' cap') p)

/-- The first stage, all matches. The paths are the identity outside the moving sets. -/
def HistoryInitialMatch.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ t : Tests, t.Valid → ∃ K : ℕ, 1 ≤ K ∧
  ∀ (k D : ℕ) (b B : ℝ), 1 ≤ b → 1 ≤ B →
  ∀ (R R' : ℕ) [NeZero R] [NeZero R'], K ≤ R → K ≤ R' →
  ∀ (rules : InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs n)
    (rules' : InitialLabel R' → MoveRule (Site R' R') Empty (Site R' R') id noObs n),
    RuleFamily (initialPassData t b) Set.univ b B k D rules →
    RuleFamily (initialPassData t b) Set.univ b B k D rules' →
    (∀ j, (rules j).PathMaps B) → (∀ j, (rules' j).PathMaps B) →
  ∀ same : Bool,
    EndpointMatches (initialPassData t b) (initialPassData t b) D true same rules rules' →
  ∀ (E : PathEquivs rules) (E' : PathEquivs rules') (budget cap budget' cap' : ℕ),
  ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) (l : ℕ), A.Nonempty →
    K * (D + 1) ≤ l → ∀ m : Match A A' l, m.sameGrid = same →
  ∀ p : RulePatchMap (id : Site R R → Site R R) noObs (id : Site R' R' → Site R' R') noObs m,
    Nonempty (MatchedRules (initialData t b rules E budget cap)
      (initialData t b rules' E' budget' cap') p)

/-- The last stage between the two tori, when the match respects the terminal intervals
(P2:L1463, L5821-5823; second clause of Stiff.Chain.TerminalMatched). The paths are the identity
outside the moving sets. -/
def HistoryTerminalMatch.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ t : Tests, t.Valid → ∀ (cut : PassProfile 1 2) (a₂ : ℝ), 8 < a₂ →
  ∃ K : ℕ, 1 ≤ K ∧ ∀ (k D : ℕ) (b B : ℝ), 1 ≤ b → 1 ≤ B →
  ∀ (R R' : ℕ) [NeZero R] [NeZero R'], K ≤ R → K ≤ R' →
  ∀ (U : Config (Site R R) n → ℝ) (U' : Config (Site R' R') n → ℝ),
  ∀ (rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n)
    (rules' : Bond R' → MoveRule (Site R' R') Empty (Site R' R') id noObs n),
    RuleFamily (terminalPassData t a₂ cut) {r | r.1 ∈ endpointRunning t} b B k D rules →
    RuleFamily (terminalPassData t a₂ cut) {r | r.1 ∈ endpointRunning t} b B k D rules' →
    (decide (4 ≤ n) = true →
      (∀ j, (rules j).PathMaps B) ∧ ∀ j, (rules' j).PathMaps B) →
    EndpointMatches (terminalPassData t a₂ cut) (terminalPassData t a₂ cut) D
      (decide (4 ≤ n)) false rules rules' →
  ∀ (E : PathEquivs rules) (E' : PathEquivs rules') (budget cap budget' cap' : ℕ),
  ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) (l : ℕ), A.Nonempty →
    K * (D + 1) ≤ l → ∀ m : Match A A' l, m.sameGrid = false →
    (∀ x : Compact.neighbourhood A l,
      (x.val.1.val ∈ terminalAxis t.mesh R ↔
        (m.equiv x).val.1.val ∈ terminalAxis t.mesh R') ∧
      (x.val.2.val ∈ terminalAxis t.mesh R ↔
        (m.equiv x).val.2.val ∈ terminalAxis t.mesh R')) →
  ∀ p : RulePatchMap (id : Site R R → Site R R) noObs (id : Site R' R' → Site R' R') noObs m,
    Nonempty (MatchedRules (terminalData t U b rules E budget cap)
      (terminalData t U' b rules' E' budget' cap') p)

end SigmaModel
