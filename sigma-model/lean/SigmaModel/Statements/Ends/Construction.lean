module

public import SigmaModel.Defs.Ends.Construction
public import SigmaModel.Statements.Moves.Matching

/-!
# u.cpt.local-drop-test, u.cpt.mark-mass, p.cpt.moves (n=3, P2:L1684–1769)
The smoothed tests, and the Haar rotations of one square without and with observations.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

noncomputable section

/-- The smoothed tests of the replacements, P2:L1724–1730, L1740–1747, L1769. Sharp tests at
intermediate thresholds are averaged with `Bg.ZonalSmoothing` over the sites of a fixed patch,
with the radius chosen last; the energy enters through `CompactLocalIncrement`. -/
def CompactReplacementWeights.Stmt : Prop :=
  ∀ C c agr : ℝ, 0 < C → 0 < c → 0 < agr →
  ∀ d : Tests, d.Valid → (8 * d.T) ^ (1 / p) < d.τ / 32 → d.δ ≤ 1 →
  ∀ Cw dstar : ℝ, 0 < Cw → 0 < dstar →
    (∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ x : Site R R,
      (∑ e : Bond R, Real.exp (-d.rate * bondDistance x e)) ≤ Cw * d.rate⁻¹ ^ 2) →
  ∀ s₀ kf Dsw : ℕ, ∃ (B : ℕ → ℝ) (D : ℕ), kf ≤ D ∧
  ∀ (R' : ℕ) [NeZero R'], 100 * (D + 1) ≤ R' → ∀ U' : Config (Site R' R') 3 → ℝ,
    IsRegularEnergy d.τ C c U' → IncrementMatch true d.τ C agr s₀ U' U' →
    ReferenceSymmetry d.τ U' →
  ∃ w' : Bool → Site R' R' → ℕ → Config (Site R' R' ⊕ Site R' R') 3 → ℝ,
    ReplacementWeights d U' Cw dstar B kf D Dsw w' ∧
    ReplacementWeightsAgree kf D true w' w' ∧
    (∀ σ : Site R' R' ≃ Site R' R', TorusSymmetry σ → ∀ high y r, r ≤ kf → ∀ z,
      w' high (σ y) r (z ∘ Sum.map σ.symm σ.symm) = w' high y r z) ∧
  ∀ (R : ℕ) [NeZero R], 100 * (D + 1) ≤ R → R ≤ R' → ∀ U : Config (Site R R) 3 → ℝ,
    IsRegularEnergy d.τ C c U → IncrementMatch true d.τ C agr s₀ U U →
    IncrementMatch false d.τ C agr s₀ U U' →
  ∃ w : Bool → Site R R → ℕ → Config (Site R R ⊕ Site R R) 3 → ℝ,
    ReplacementWeights d U Cw dstar B kf D Dsw w ∧
    ReplacementWeightsAgree kf D true w w ∧ ReplacementWeightsAgree kf D false w w'

/-- Haar rotations at the sites of a square, without observations. P2:L1708, L1722, L1750–1753,
L1769. No energy and no test enters: the weight is arbitrary. -/
def CompactSquareReplacement.Stmt : Prop :=
  ∀ (Bw : ℕ → ℝ) (kf D : ℕ), kf ≤ D → ∃ B m : ℝ, 1 ≤ B ∧ 0 < m ∧
  ∃ F : (R : ℕ) → [NeZero R] → Site R R → ℕ → (Config (Site R R ⊕ Site R R) 3 → ℝ) →
      MoveRule (Site R R) Empty (Site R R) id noObs 3,
    (∀ (R : ℕ) [NeZero R], 100 * (D + 1) ≤ R → ∀ (y : Site R R) (r : ℕ), r ≤ kf → ∀ w,
      SquareWeight w y r D Bw → (F R y r w).SquareRule w y r B kf D ∧
      ∀ (s : Config (Site R R) 3 × Config Empty 3) (q' : Config (Site R R) 3),
        (∀ z ∉ ball y r, q' z = s.1 z) → w (joinState (s.1, q')) = 1 → m ≤ (F R y r w).mass s) ∧
    (∀ (R R' : ℕ) [NeZero R] [NeZero R'], 100 * (D + 1) ≤ R → 100 * (D + 1) ≤ R' →
      ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) (S : ℕ) (m : Match A A' S)
        (P : RulePatchMap id noObs id noObs m), 2 * D ≤ S → ∀ y : neighbourhood A S,
        y.val ∈ neighbourhood A (S - 2 * D) → ∀ r, r ≤ kf → ∀ w w',
        SquareWeight w y.val r D Bw → SquareWeight w' (m.equiv y).val r D Bw →
        (∀ z z', (∀ x : neighbourhood A S, z (.inl x.val) = z' (.inl (m.equiv x).val) ∧
          z (.inr x.val) = z' (.inr (m.equiv x).val)) → w z = w' z') →
        P.rulesAgree (F R y.val r w) (F R' (m.equiv y).val r w') false) ∧
    ∀ (R : ℕ) [NeZero R], 100 * (D + 1) ≤ R → ∀ σ : Site R R ≃ Site R R, TorusSymmetry σ →
      ∀ (y : Site R R) (r : ℕ), r ≤ kf → ∀ w w',
        SquareWeight w y r D Bw → SquareWeight w' (σ y) r D Bw →
        (∀ z, w' (z ∘ Sum.map σ.symm σ.symm) = w z) →
        RuleCarried σ σ (Equiv.refl Empty) false (F R y r w) (F R (σ y) r w')

/-- Haar rotations at the sites of a square and at every touched observation, with the transport
of `CompactMeanTransport` and the bump of P2:L1710–1714. All noise chords stay fixed. -/
def CompactObservedReplacement.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ → ∀ L : ℕ, 10 ≤ L → ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ (Bw : ℕ → ℝ) (kf D : ℕ), kf ≤ D → ∃ B m : ℝ, 1 ≤ B ∧ 0 < m ∧
  ∃ F : (g : Grid) → g.X → ℕ → (Config (g.X ⊕ g.X) 3 → ℝ) → MoveRule g.X g.Y g.Y g.index id 3,
    (∀ g : Grid, g.Legal → g.L = L → 100 * (D + 1) ≤ g.coarse → ∀ (y : g.X) (r : ℕ), r ≤ kf →
      ∀ w, SquareWeight w y r D Bw → (F g y r w).SquareRule w y r B kf D ∧
      (∀ d : Tests, d.τ ≤ τ₀ → ∀ cnoise, g.NoiseMoves φ d (F g y r w) cnoise false) ∧
      ∀ (s : Config g.X 3 × Config g.Y 3) (q' : Config g.X 3),
        s.1 ∈ chart (τ₀ / 8) → q' ∈ chart (τ₀ / 8) →
        (∀ z ∉ ball y r, q' z = s.1 z) → w (joinState (s.1, q')) = 1 → m ≤ (F g y r w).mass s) ∧
    (∀ g g' : Grid, g.Legal → g'.Legal → g.L = L → g'.L = L →
      100 * (D + 1) ≤ g.coarse → 100 * (D + 1) ≤ g'.coarse →
      ∀ (A : Finset g.Y) (A' : Finset g'.Y) (S : ℕ) (m : Match A A' S)
        (P : RulePatchMap g.index id g'.index id m), P.GridOffsets → 2 * D ≤ S →
        ∀ y : {x : g.X // g.index x ∈ neighbourhood A S},
        g.index y.val ∈ neighbourhood A (S - 2 * D) → ∀ r, r ≤ kf → ∀ w w',
        SquareWeight w y.val r D Bw → SquareWeight w' (P.fine y).val r D Bw →
        (∀ z z', (∀ x : {x : g.X // g.index x ∈ neighbourhood A S},
          z (.inl x.val) = z' (.inl (P.fine x).val) ∧
          z (.inr x.val) = z' (.inr (P.fine x).val)) → w z = w' z') →
        P.rulesAgree (F g y.val r w) (F g' (P.fine y).val r w') false) ∧
    ∀ g : Grid, g.Legal → g.L = L → 100 * (D + 1) ≤ g.coarse →
      ∀ (σ : g.Y ≃ g.Y) (f : g.X ≃ g.X), g.Symmetry σ f → g.remainder = 0 →
      ∀ (y : g.X) (r : ℕ), r ≤ kf → ∀ w w',
        SquareWeight w y r D Bw → SquareWeight w' (f y) r D Bw →
        (∀ z, w' (z ∘ Sum.map f.symm f.symm) = w z) →
        RuleCarried σ f σ false (F g y r w) (F g (f y) r w')

end
end SigmaModel
