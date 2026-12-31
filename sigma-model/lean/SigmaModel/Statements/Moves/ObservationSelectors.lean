module

public import SigmaModel.Statements.Moves.Normalization

/-! p.cpt.moves (P2:L1586–1754, L1769). Observation selectors with flows and replacements. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

noncomputable section

/-- The selectors of one grid: maps, supports, certificates and masses. P2:L1684–1754. -/
def ObservationMoveInput.Selectors {n : ℕ} (a : ObservationMoveInput n)
    (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b B c₀ cpath cnoise mmin : ℝ) (k k₀ kf D Dsw : ℕ) (paths : Bool) (sel : a.Rules) : Prop :=
  let q := a.g.movePassData φ d cτ cm b 1 a.A a.S a.j₀ a.M
  (∀ j, (sel j).IsSelector ∧ (sel j).Local ∧ (sel j).BlockMaps ∧ (sel j).RotationEquivariant ∧
    (sel j).SmoothMaps B ∧ (sel j).WeightBounds b B ∧
    (sel j).centre = q.centre j ∧ (sel j).moving.Nonempty ∧
    (sel j).moving ⊆ ball (q.centre j) k ∧ (sel j).patch ⊆ ball (q.centre j) D ∧
    q.patch j ⊆ (sel j).patch ∧ ball (q.centre j) k₀ ⊆ (sel j).patch ∧
    ∀ Q ∈ q.cutoffs, (Q ∩ (sel j).moving).Nonempty → Q ⊆ (sel j).patch) ∧
  (∀ j, (sel j).Descends (a.g.Aincoming φ d a.I.U) {r | r.1 ∈ chart d.τ} c₀ ∧
    (sel j).ChordMargin d.τ ∧
    (paths = true → (sel j).PathMaps B ∧
      (sel j).PathDescent (a.g.Aincoming φ d a.I.U) {r | r.1 ∈ chart d.τ} b B cpath) ∧
    (sel j).SpinMoves d a.I.U kf Dsw c₀ paths ∧
    a.g.NoiseMoves φ d (sel j) cnoise paths ∧
    (∀ mark, (sel j).kind mark ≠ if paths then .replacement else .flow) ∧
    ∀ r ∈ a.g.running φ d,
      ((∃ e : Bond a.g.fine, a.g.index e.1 ∈ ball (q.centre j) k₀ ∧ 2 * d.δ ≤ chord r.1 e) ∨
        ∃ Y ∈ ball (q.centre j) k₀, 2 * d.δ ≤ a.g.noiseChord φ r.1 r.2 Y) →
      mmin ≤ (sel j).mass r) ∧
  ∀ x : a.g.Y, ((Finset.univ.filter fun j => x ∈ (sel j).moving).card : ℝ) ≤ B

/-- Selectors depend on the test only through its patch, so matched patches suffice.
P2:L1726–1738, L1769. -/
def ObservationMoveInput.SelectorsMatch {n : ℕ} (a a' : ObservationMoveInput n)
    (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b : ℝ) (D : ℕ) (paths same : Bool) (sel : a.Rules) (sel' : a'.Rules) : Prop :=
  let q := a.g.movePassData φ d cτ cm b 1 a.A a.S a.j₀ a.M
  let q' := a'.g.movePassData φ d cτ cm b 1 a'.A a'.S a'.j₀ a'.M
  ∀ (j : a.g.TestLabel) (j' : a'.g.TestLabel) (s : ℕ), 10 * (D + 1) ≤ s →
    (q.patch j).Nonempty →
    ∀ m : Match (q.patch j) (q'.patch j') s, m.sameGrid = same →
    ∀ P : RulePatchMap a.g.index id a'.g.index id m, P.GridOffsets →
      P.rulesAgree (sel j) (sel' j') paths

def ObservationMoveInput.SelectorsSymmetric {n : ℕ} (a : ObservationMoveInput n)
    (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b : ℝ) (paths : Bool) (sel : a.Rules) : Prop :=
  ∀ (σ : a.g.Y ≃ a.g.Y) (f : a.g.X ≃ a.g.X), a.g.Symmetry σ f →
    SymmetricRules (a.g.movePassData φ d cτ cm b 1 a.A a.S a.j₀ a.M).stencil paths sel σ f σ

/-- The construction proper, Steps 1, 2, 5 and 6 with the switch of Step 4, for n≥4.
P2:L1586–1649, L1684–1754, L1769. -/
def CompactObservationSelectors.Stmt : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (L : ℕ), 10 ≤ L → ∀ C c cstar Cstar csp agr : ℝ,
      0 < C → 0 < c → 0 < cstar → 0 < Cstar → 0 < csp → 0 < agr →
    ∀ π : PassProfile 1 2, ∃ ζ₀ τ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ ζ₀ → 0 < τ → τ ≤ τ₀ →
    ∀ ν : ℝ, 0 < ν → ν < τ / 32 →
    ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ T : ℝ, 0 < T → T ≤ T₀ →
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1 ∧
    ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ d : Tests, d.Valid → d.penProfile = π → d.ζ = ζ → d.τ = τ →
      d.T = T → d.rate = ω → d.ν₀ = ν → d.δ ≤ δ₀ →
    ∀ (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)),
    ∀ s₀ k₀ : ℕ,
    ∃ (c₀ cpath cnoise : ℝ) (kf : ℕ), 0 < c₀ ∧ 0 < cpath ∧ 0 < cnoise ∧
    ∀ Dsw : ℕ, ∃ (B mmin b₀ : ℝ) (k : ℕ), 1 ≤ B ∧ 0 < mmin ∧ 1 ≤ b₀ ∧ 0 < k ∧
    ∀ b : ℝ, b₀ ≤ b → let D := ⌈B * (1 + Real.log b)⌉₊
    ∀ Cpass : ℝ, ∀ ref : ObservationMoveInput n,
      ref.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1 →
      ref.g.remainder = 0 → ReferenceSymmetry τ ref.I.U →
    ∃ selRef : ref.Rules,
      ref.Selectors φ d cτ cm b B c₀ cpath cnoise mmin k k₀ kf D Dsw true selRef ∧
      ref.SelectorsMatch ref φ d cτ cm b D true true selRef selRef ∧
      ref.SelectorsSymmetric φ d cτ cm b true selRef ∧
    ∀ a : ObservationMoveInput n,
      a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1 →
      a.g.fine ≤ ref.g.fine →
      IncrementMatch false τ C agr s₀ a.I.U ref.I.U →
    ∃ sel : a.Rules,
      a.Selectors φ d cτ cm b B c₀ cpath cnoise mmin k k₀ kf D Dsw true sel ∧
      a.SelectorsMatch a φ d cτ cm b D true true sel sel ∧
      a.SelectorsMatch ref φ d cτ cm b D true false sel selRef

/-- The construction at n=3, Steps 3–6. P2:L1651–1684, L1686–1754, L1769. -/
def CompactReplacementSelectors.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ cstar Cstar csp : ℝ, 0 < cstar → 0 < Cstar → 0 < csp →
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (L : ℕ), 10 ≤ L → ∀ C c agr : ℝ, 0 < C → 0 < c → 0 < agr →
    ∀ π : PassProfile 1 2, ∃ ζ₀ τ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ ζ₀ → 0 < τ → τ ≤ τ₀ →
    ∀ ν : ℝ, 0 < ν → ν < τ / 32 →
    ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ T : ℝ, 0 < T → T ≤ T₀ →
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1 ∧
    ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
    ∀ (A₀ : ℝ) (D₀ : ℕ), 0 < A₀ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ d : Tests, d.Valid → d.penProfile = π → d.ζ = ζ → d.τ = τ →
      d.T = T → d.rate = ω → d.ν₀ = ν → d.δ ≤ δ₀ →
    ∀ (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)),
    ∀ s₀ k₀ : ℕ, (s₀ : ℝ) ≤ A₀ * (1 + |Real.log d.δ|) ^ D₀ →
    ∃ (c₀ cnoise : ℝ) (kf : ℕ), 0 < c₀ ∧ 0 < cnoise ∧
    ∀ Dsw : ℕ, ∃ (B mmin b₀ : ℝ) (k D : ℕ), 1 ≤ B ∧ 0 < mmin ∧ 1 ≤ b₀ ∧ 0 < k ∧ 0 < D ∧
    ∀ b : ℝ, b₀ ≤ b →
    ∀ Cpass : ℝ, ∀ ref : ObservationMoveInput 3,
      ref.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1 →
      ref.g.remainder = 0 → ReferenceSymmetry τ ref.I.U →
    ∃ selRef : ref.Rules,
      ref.Selectors φ d cτ cm b B c₀ 0 cnoise mmin k k₀ kf D Dsw false selRef ∧
      ref.SelectorsMatch ref φ d cτ cm b D false true selRef selRef ∧
      ref.SelectorsSymmetric φ d cτ cm b false selRef ∧
    ∀ (a : ObservationMoveInput 3) (Kbar : Matrix a.g.X a.g.X ℝ),
      a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b 1 →
      IsQuadratic cstar Cstar csp Kbar → SparseDefect ε csp a.I.K Kbar →
      (∀ v x y, Kbar (x + v) (y + v) = Kbar x y) →
      a.g.fine ≤ ref.g.fine →
      IncrementMatch false τ C agr s₀ a.I.U ref.I.U →
    ∃ sel : a.Rules,
      a.Selectors φ d cτ cm b B c₀ 0 cnoise mmin k k₀ kf D Dsw false sel ∧
      a.SelectorsMatch a φ d cτ cm b D false true sel sel ∧
      a.SelectorsMatch ref φ d cτ cm b D false false sel selRef

end
end SigmaModel
