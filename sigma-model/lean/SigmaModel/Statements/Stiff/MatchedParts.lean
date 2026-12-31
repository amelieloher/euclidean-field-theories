module

public import SigmaModel.Statements.Stiff.GridParts

/-!
# p.grad.grids: the parts of MatchedChangeField and MatchedChangeGrid
P2:L2764–2782, L2800–2851. The match of fine sites, the geometry of the common graph, the spins at
one point z of the disk for the two grids and the two endpoints, and the two halves of
`MatchedChangeField`.

A match of blocks about a set with several components need not come from one translation of the
fine sites, since the long intervals may lie between the components. Therefore the fine matches
are asked about connected sets of blocks only, and the change of an energy is made one component
at a time. The fields between two such steps stay in the chart, since the endpoints agree outside
the changed blocks.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped ContDiff

namespace SigmaModel

noncomputable section

/-- The spins in projection coordinates at the centres, P2:L2785–2788. -/
def IsDiskField {g : Grid} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : ConditionalData g d) (V : Config g.Y (d+1)) (fr : Amb (d+1) → Amb d → Amb (d+1))
    (emb : g.X ↪ ι) (z : EuclidCoords ι d) (q : Config g.X (d+1)) : Prop :=
  ∀ x, (q x : Amb (d+1)) =
    spinAt (D.centres V x : Amb (d+1)) (fr (D.centres V x)) (euclidSite z (emb x))

/-- Any two blocks of the set are joined by a chain of adjacent blocks in it. -/
def BlockConnected {R : ℕ} (B : Finset (Site R R)) : Prop :=
  ∀ Y ∈ B, ∀ Z ∈ B, Relation.ReflTransGen (fun U W => W ∈ B ∧ siteDist U W ≤ 1) Y Z

/-- P2:L973–978, L2764–2770. The fine sites about a connected set of blocks in the inner quarter
of a match have a match of margin Ls/4, given by the lift. It serves `IncrementMatch` on the fine
torus, for a set of sites and for a single site. Compare `CompactFineMatch`, where the margin has
no factor L. -/
def GluedFineMatch.Stmt : Prop :=
  ∀ g g' : Grid, g.Legal → g'.Legal → g.L = g'.L →
  ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s : ℕ) (m : Match A A' s), 16 ≤ s →
    (m.sameGrid = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) →
    (m.sameGrid = false → g.fine ≤ g'.fine ∧ g.coarse ≤ g'.coarse ∧ g'.remainder = 0) →
  ∀ P : RulePatchMap g.index id g'.index id m, P.GridOffsets →
  ∀ B₀ : Finset g.Y, B₀ ⊆ neighbourhood A (s/4) → BlockConnected B₀ →
  ∀ F : Finset g.X, F.Nonempty → (∀ x ∈ F, g.index x ∈ B₀) →
    ∃ (F' : Finset g'.X) (m' : Match F F' (g.L*s/4)), m'.sameGrid = m.sameGrid ∧
      ∀ x : neighbourhood F (g.L*s/4), g.index x.val ∈ neighbourhood A (3*s/4) ∧
        ∃ hx : g.index x.val ∈ neighbourhood A s,
          (m'.equiv x).val = (P.fine ⟨x.val, hx⟩).val

/-- P2:L2764–2782, L2829. The common graph near the changed set. Distances do not grow, lifted
sites are identified, the changed set is the same seen from both grids, and a ball about it of
radius Ls/20 lies in the inner quarter of the common patch. -/
def GluedGeometry.Stmt : Prop :=
  ∀ g g' : Grid, g.Legal → g'.Legal → g.L = g'.L →
  ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s j : ℕ) (m : Match A A' s), A.Nonempty →
    1000*(j+g.L+2) ≤ 2*s+1 →
    (m.sameGrid = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) →
    (m.sameGrid = false → 4*g.fine ≤ g'.fine ∧ 4*g.coarse ≤ g'.coarse) →
  ∀ P : RulePatchMap g.index id g'.index id m, P.GridOffsets →
  ∀ (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P), IsGluing P i i' →
    (∀ x y, (gluedGraph P).dist (i x) (i y) ≤ siteDist x y) ∧
    (∀ x y, (gluedGraph P).dist (i' x) (i' y) ≤ siteDist x y) ∧
    (∀ x : {x : g.X // g.index x ∈ neighbourhood A s},
      g.index x.val ∈ neighbourhood A (3*s/4) → i' (P.fine x).val = i x.val) ∧
    (∀ x : g.X, i x ∈ gluedChange P j ↔ g.index x ∈ neighbourhood A (2*j+1)) ∧
    (∀ x : g'.X, i' x ∈ gluedChange P j ↔ g'.index x ∈ neighbourhood A' (2*j+1)) ∧
    ∀ x : Glued P, (∃ y ∈ gluedChange P j, 20*(gluedGraph P).dist x y ≤ g.L*s) →
      ∃ u : g.X, g.index u ∈ neighbourhood A (s/4) ∧ i u = x

/-- P2:L2785–2788, L2800–2817, L2829–2832. At a point of the disk the spins of both grids and both
endpoints exist, lie in the chart with a margin, agree at lifted sites, and change only over the
blocks near A. Sources: `CentreAgreement` in `ConditionalPair`, `Grid.LocalCentres`, `RegularOutput`
for the chart, `GluedGeometry`. -/
def DiskFieldMatch.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ trunc : PassProfile (1/32) (1/16), ∀ η csp : ℝ, 0 < η → 0 < csp →
  ∃ L₀ : ℕ, 1000000 < L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*min csp η →
  ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∀ (g g' : Grid) (D : ConditionalData g d) (D' : ConditionalData g' d) (s₀ : ℕ) (same : Bool),
    1000*(j+L+2) ≤ s₀ →
    ConditionalPair φ tests trunc L c B a csp M' p Cc ac Ch ch vh η (fun _ => M) Ader j s₀ same
      D D' →
  ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s : ℕ) (m : Match A A' s), A.Nonempty → s₀ ≤ 2*s+1 →
    m.sameGrid = same →
  ∀ P : RulePatchMap g.index id g'.index id m, P.GridOffsets →
  ∀ (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P), IsGluing P i i' →
  ∀ fr : Amb (d+1) → Amb d → Amb (d+1), IsSpinFrame fr →
  ∀ (V : Bool → Config g.Y (d+1)) (V' : Bool → Config g'.Y (d+1)), MatchedFields tests.τ m V V' →
  ∀ z ∈ diskDomain tests.σ,
    ∃ (q : Bool → Config g.X (d+1)) (q' : Bool → Config g'.X (d+1)),
      (∀ t, IsDiskField D (V t) fr i z (q t) ∧ q t ∈ chart (tests.τ/2) ∧
        IsDiskField D' (V' t) fr i' z (q' t) ∧ q' t ∈ chart (tests.τ/2)) ∧
      (∀ (t : Bool) (x : {x : g.X // g.index x ∈ neighbourhood A s}),
        g.index x.val ∈ neighbourhood A (3*s/4) →
          D.centres (V t) x.val = D'.centres (V' t) (P.fine x).val ∧
            q t x.val = q' t (P.fine x).val) ∧
      (∀ x, g.index x ∉ neighbourhood A (2*j+1) →
        D.centres (V true) x = D.centres (V false) x ∧ q true x = q false x) ∧
      ∀ x, g'.index x ∉ neighbourhood A' (2*j+1) →
        D'.centres (V' true) x = D'.centres (V' false) x ∧ q' true x = q' false x

/-- P2:L2833–2841 for the energy. A change of the spins over the blocks near A, at lifted sites the
same on both grids, changes the two energies by almost the same amount. The components of the set
of changed blocks are changed one after the other. Source: `GluedFineMatch`. -/
def ClusterIncrement.Stmt : Prop :=
  ∀ (n : ℕ) (g g' : Grid), g.Legal → g'.Legal → g.L = g'.L →
  ∀ (τ η : ℝ) (s₀ : ℕ) (same : Bool) (U : Config g.X n → ℝ) (U' : Config g'.X n → ℝ),
    0 < τ → 0 < η → IncrementMatch same τ 1 η s₀ U U' →
  ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s r : ℕ) (m : Match A A' s), m.sameGrid = same →
    16 ≤ s → 4*r ≤ s → s₀ ≤ g.L*s/4 →
    (same = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) →
    (same = false → g.fine ≤ g'.fine ∧ g.coarse ≤ g'.coarse ∧ g'.remainder = 0) →
  ∀ P : RulePatchMap g.index id g'.index id m, P.GridOffsets →
  ∀ (q : Bool → Config g.X n) (q' : Bool → Config g'.X n),
    (∀ t, q t ∈ chart τ ∧ q' t ∈ chart τ) →
    (∀ x, g.index x ∉ neighbourhood A r → q true x = q false x) →
    (∀ x, g'.index x ∉ neighbourhood A' r → q' true x = q' false x) →
    (∀ (t : Bool) (x : {x : g.X // g.index x ∈ neighbourhood A s}),
      g.index x.val ∈ neighbourhood A (3*s/4) → q t x.val = q' t (P.fine x).val) →
    |(U (q true) - U (q false)) - (U' (q' true) - U' (q' false))| ≤
      (Finset.univ.filter fun x : g.X => g.index x ∈ neighbourhood A r).card *
        Real.exp (-η * ((g.L*s/4 : ℕ) : ℝ))

/-- P2:L2842–2846 on one grid. The change of the coarse field on A changes the potential in
projection coordinates; its derivative at a fine site decays in the distance of the site to the
blocks near A. Only one conditional step occurs. Sources: agreement in `StepRegular` and
`HistoryControl`, `Grid.LocalCentres`. -/
def CentreChangeDecay.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ C : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧ 0 < C ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d, D.φ = φ → D.tests = tests → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (emb : g.X ↪ ι),
  ∀ fr : Amb (d+1) → Amb d → Amb (d+1), IsSpinFrame fr →
  ∀ (A : Finset g.Y) (V : Bool → Config g.Y (d+1)), (∀ t, V t ∈ chart tests.τ) →
    (∀ Y ∉ A, V false Y = V true Y) →
    let G := fun t => diskBase D (V t) (fun x => fr (D.centres (V t) x)) emb
    ∀ z ∈ diskDomain tests.σ,
      (∀ y : ι, y ∉ Set.range emb →
        euclidSite (euclidGrad (fun z => G true z - G false z) z) y = 0) ∧
      ∀ (x : g.X) (l : ℕ),
        (∀ u : g.X, g.index u ∈ neighbourhood A (2*j+1) → l ≤ siteDist x u) →
        ‖euclidSite (euclidGrad (fun z => G true z - G false z) z) (emb x)‖ ≤
          C * Real.exp (-4*rate*l/L)

/-- The first half of `MatchedChangeField`, P2:L2829–2841: the changed set and the values. The
energies by `ClusterIncrement`, the histories by `HistoryIncrement` with the match of
`HistoryPatchMatch`, and the noise exactly. Source of the spins: `DiskFieldMatch`. -/
def MatchedChangeValue.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∃ rate₀ : ℝ, 0 < rate₀ ∧ ∀ rate : ℝ, 0 < rate → rate ≤ rate₀ →
  ∀ η csp : ℝ, 0 < η → η < rate → 0 < csp →
  ∃ L₀ : ℕ, 1000000 < L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*min csp η →
  ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ CL : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧ 0 < CL ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ (g g' : Grid) (D : ConditionalData g d) (D' : ConditionalData g' d) (s₀ : ℕ) (same : Bool),
    b₀ ≤ D.b → 1000*(j+L+2) ≤ s₀ →
    ConditionalPair φ tests trunc L c B a csp M' p Cc ac Ch ch vh η (fun _ => M) Ader j s₀ same
      D D' →
  ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s : ℕ) (m : Match A A' s), A.Nonempty → s₀ ≤ 2*s+1 →
    m.sameGrid = same →
  ∀ P : RulePatchMap g.index id g'.index id m, P.GridOffsets →
  ∀ (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P), IsGluing P i i' →
  ∀ fr : Amb (d+1) → Amb d → Amb (d+1), IsSpinFrame fr →
  ∀ (V : Bool → Config g.Y (d+1)) (V' : Bool → Config g'.Y (d+1)), MatchedFields tests.τ m V V' →
    let G := gluedPotential P D D' V V' fr i i'
    let X := gluedChange P j
    X.Nonempty ∧ (X.card : ℝ) ≤ CL*(1+j)^2*A.card ∧
    ∀ z ∈ diskDomain tests.σ,
      |G true true z - G true false z - G false true z + G false false z| ≤
        CL * X.card * Real.exp (-4*rate*s)

/-- The second half of `MatchedChangeField`, P2:L2842–2846: the derivatives on each grid.
`CentreChangeDecay` on the two grids, with the distances compared by `GluedGeometry`. -/
def MatchedChangeDecay.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∃ rate₀ : ℝ, 0 < rate₀ ∧ ∀ rate : ℝ, 0 < rate → rate ≤ rate₀ →
  ∀ η csp : ℝ, 0 < η → η < rate → 0 < csp →
  ∃ L₀ : ℕ, 1000000 < L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*min csp η →
  ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ CL : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧ 0 < CL ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ (g g' : Grid) (D : ConditionalData g d) (D' : ConditionalData g' d) (s₀ : ℕ) (same : Bool),
    b₀ ≤ D.b → 1000*(j+L+2) ≤ s₀ →
    ConditionalPair φ tests trunc L c B a csp M' p Cc ac Ch ch vh η (fun _ => M) Ader j s₀ same
      D D' →
  ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s : ℕ) (m : Match A A' s), A.Nonempty → s₀ ≤ 2*s+1 →
    m.sameGrid = same →
  ∀ P : RulePatchMap g.index id g'.index id m, P.GridOffsets →
  ∀ (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P), IsGluing P i i' →
  ∀ fr : Amb (d+1) → Amb d → Amb (d+1), IsSpinFrame fr →
  ∀ (V : Bool → Config g.Y (d+1)) (V' : Bool → Config g'.Y (d+1)), MatchedFields tests.τ m V V' →
    let G := gluedPotential P D D' V V' fr i i'
    ∀ z ∈ diskDomain tests.σ, ∀ (grid : Bool) (x : Glued P) (l : ℕ),
      (∀ y ∈ gluedChange P j, l ≤ (gluedGraph P).dist x y) →
        ‖euclidSite (euclidGrad (fun z => G true grid z - G false grid z) z) x‖ ≤
          CL * Real.exp (-4*rate*l/L)

end
end SigmaModel
