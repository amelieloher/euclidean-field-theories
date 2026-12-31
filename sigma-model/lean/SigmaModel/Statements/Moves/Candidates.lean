module

public import SigmaModel.Defs.Moves.Candidates
public import SigmaModel.Statements.Moves.Matching

/-!
# u.cpt.noise-flow, p.cpt.moves (P2:L1716–1720, L973–978, L1769)
The noise candidate for every n ≥ 3, and fine matches from matches of blocks.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

noncomputable section

/-- The flow of one observation towards its block mean, P2:L1716–1720, for every n≥3. It has a
path; without paths only its endpoints are used. -/
def CompactNoiseCandidate.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ L : ℕ, 10 ≤ L → ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ d : Tests, d.Valid → d.τ ≤ τ₀ → d.ν₀ < d.τ / 32 → (8 * d.T) ^ (1 / p) < d.τ / 32 →
  ∃ B m c : ℝ, 1 ≤ B ∧ 0 < m ∧ 0 < c ∧
  ∃ F : (g : Grid) → g.Y → MoveRule g.X g.Y g.Y g.index id n,
    (∀ g : Grid, g.Legal → g.L = L → ∀ Y : g.Y,
      (F g Y).IsCandidate B Y 0 0 ∧ (F g Y).PathMaps B ∧ (∀ mark, (F g Y).kind mark = .noise) ∧
      (∀ mark t r, ((F g Y).path mark t r).1 = r.1) ∧ g.NoiseMoves φ d (F g Y) c true ∧
      (∀ U : Config g.X n → ℝ, (F g Y).Descends (g.Aincoming φ d U) {r | r.1 ∈ chart d.τ} c ∧
        ∀ b, 1 ≤ b →
          (F g Y).PathDescent (g.Aincoming φ d U) {r | r.1 ∈ chart d.τ} b B c) ∧
      ∀ r ∈ g.running φ d, 2 * d.δ ≤ g.noiseChord φ r.1 r.2 Y → m ≤ (F g Y).mass r) ∧
    (∀ g g' : Grid, g.Legal → g'.Legal → g.L = L → g'.L = L →
      ∀ (A : Finset g.Y) (A' : Finset g'.Y) (S : ℕ) (m : Match A A' S)
        (P : RulePatchMap g.index id g'.index id m), P.GridOffsets →
        ∀ Y : neighbourhood A S, P.rulesAgree (F g Y.val) (F g' (m.equiv Y).val) true) ∧
    ∀ g : Grid, g.Legal → g.L = L → g.remainder = 0 →
      ∀ (σ : g.Y ≃ g.Y) (f : g.X ≃ g.X), g.Symmetry σ f →
      ∀ Y : g.Y, RuleCarried σ f σ true (F g Y) (F g (σ Y))

/-- A match of blocks with equal offsets is a match of fine sites. P2:L973–978, L1726, L1769.
It is needed to use the increment bounds of the fine torus on matches of blocks. -/
def CompactFineMatch.Stmt : Prop :=
  ∀ g g' : Grid, g.Legal → g'.Legal → g.L = g'.L → ∀ D : ℕ,
    100 * (D + 1) ≤ g.coarse → 100 * (D + 1) ≤ g'.coarse →
    ∀ (A : Finset g.Y) (A' : Finset g'.Y) (S : ℕ) (m : Match A A' S),
      (m.sameGrid = true → g.fine = g'.fine) → (m.sameGrid = false → g.fine ≤ g'.fine) →
    ∀ P : RulePatchMap g.index id g'.index id m, P.GridOffsets → 4 * D ≤ S →
    ∀ y : {x : g.X // g.index x ∈ neighbourhood A S},
      g.index y.val ∈ neighbourhood A (S - 4 * D) →
    ∃ m' : Match {y.val} {(P.fine y).val} (2 * D), m'.sameGrid = m.sameGrid ∧
      ∀ (x : neighbourhood {y.val} (2 * D)) (hx : g.index x.val ∈ neighbourhood A S),
        (m'.equiv x).val = (P.fine ⟨x.val, hx⟩).val

end
end SigmaModel
