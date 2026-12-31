module

public import SigmaModel.Defs.Stiff.Glued
public import SigmaModel.Statements.Stiff.Disk
public import SigmaModel.Statements.Hist.Matches
public import SigmaModel.Statements.Moves.Matching

/-!
# p.grad.grids, division of the increment estimate, P2:L2762–2885
The four integrals on one graph (Step 1), the bounds of the derivatives in the two
interpolation parameters (Step 3), and the closing covariance estimate (Step 4).
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped ContDiff

namespace SigmaModel

noncomputable section

/-- P2:L973–978, L2764–2766. A match of coarse blocks contains a match of half the margin, with
the same changed sets, which lifts to the fine sites with their offsets. The blocks near the cuts
in transformed axes are dropped. Sources: `HistoryPatchMatch`, `CompactMovePatchLift`. -/
def MatchedPatch.Stmt : Prop :=
  ∀ g g' : Grid, g.Legal → g'.Legal → g.L = g'.L →
  ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s : ℕ) (m : Match A A' s), A.Nonempty →
    2*(g.L+2) ≤ s →
    (m.sameGrid = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) →
    (m.sameGrid = false → g'.remainder = 0) →
    ∃ m' : Match A A' (s/2), m'.sameGrid = m.sameGrid ∧
      (∀ n : ℕ, ∀ (V : Config g.Y n) (V' : Config g'.Y n), m.agree V V' → m'.agree V V') ∧
      ∃ P : RulePatchMap g.index id g'.index id m', P.GridOffsets

/-- P2:L2783–2796. The regular factor in projection coordinates at the centres. The constants of
the area and of the added sites are the same for all fields, so they cancel in increments.
Sources: support of the wall as in `RegularOutput`, `CompactCentreEstimates`. -/
def DiskRepresentation.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d, D.φ = φ → D.tests = tests →
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (emb : g.X ↪ ι),
    let F := fun (V : Config g.Y (d+1)) (E : Frame d g.X) (z : EuclidCoords ι d) =>
      diskBase D V E emb z + ∑ x, diskSite tests D.b (euclidSite z x)
    (∀ V ∈ chart (2*tests.τ), ∀ E : Frame d g.X,
      Stiff.IsFrame (fun x => (D.centres V x : Amb (d+1))) E →
      0 < diskPartition tests.σ D.b (F V E) ∧
      ContDiffOn ℝ ∞ (diskBase D V E emb) (diskDomain tests.σ) ∧
      ∃ K : ℝ, ∀ z ∈ diskDomain tests.σ, |diskBase D V E emb z| ≤ K ∧
        ∀ x, ‖euclidSite (euclidGrad (diskBase D V E emb) z) x‖ ≤ K) ∧
    ∀ V₀ ∈ chart (2*tests.τ), ∀ V₁ ∈ chart (2*tests.τ), ∀ E₀ E₁ : Frame d g.X,
      Stiff.IsFrame (fun x => (D.centres V₀ x : Amb (d+1))) E₀ →
      Stiff.IsFrame (fun x => (D.centres V₁ x : Amb (d+1))) E₁ →
      Real.log (g.regularFactor φ tests D.b D.incoming.U D.centres D.Z V₁) -
        Real.log (g.regularFactor φ tests D.b D.incoming.U D.centres D.Z V₀) =
      Real.log (diskPartition tests.σ D.b (F V₁ E₁)) -
        Real.log (diskPartition tests.σ D.b (F V₀ E₀))

/-- P2:L2784–2798, e.clk.disk. The covariance estimate for every mixture of the four potentials,
with distances in the common graph. Sources: `CentreDiskExtension` for the four endpoints,
`DiskCovariance` with no fixed site, `GluedGraphGrowth` for the connected graph. The rate and the
constant precede the side. -/
def GluedCovariance.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∃ rate C₀ : ℝ, 0 < rate ∧ 0 < C₀ ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ (g g' : Grid) (D : ConditionalData g d) (D' : ConditionalData g' d) (η : ℝ) (s₀ : ℕ)
    (same : Bool), b₀ ≤ D.b →
    ConditionalPair φ tests trunc L c B a csp M' p Cc ac Ch ch vh η (fun _ => M) Ader j s₀ same
      D D' →
  ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s : ℕ) (m : Match A A' s), A.Nonempty → L ≤ s →
    m.sameGrid = same →
  ∀ P : RulePatchMap g.index id g'.index id m, P.GridOffsets →
  ∀ (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P), IsGluing P i i' →
  ∀ fr : Amb (d+1) → Amb d → Amb (d+1), IsSpinFrame fr →
  ∀ (V : Bool → Config g.Y (d+1)) (V' : Bool → Config g'.Y (d+1)),
    (∀ t, V t ∈ chart (2*tests.τ) ∧ V' t ∈ chart (2*tests.τ)) →
  ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    let W := fun z => diskMix (gluedPotential P D D' V V' fr i i') u v z +
      ∑ x, diskSite tests D.b (euclidSite z x)
    let μ := diskLaw tests.σ D.b W
    IsProbabilityMeasure μ ∧
    ∀ f h : EuclidCoords (Glued P) d → ℝ,
      ContDiffOn ℝ ∞ f (diskDomain tests.σ) → ContDiffOn ℝ ∞ h (diskDomain tests.σ) →
      (∃ C : ℝ, ∀ z ∈ diskDomain tests.σ, |f z|+|h z| ≤ C ∧
        ∀ x, ‖euclidSite (euclidGrad f z) x‖+‖euclidSite (euclidGrad h z) x‖ ≤ C) →
      D.b * |euclidCov μ f h| ≤ C₀ * (L : ℝ)^2 * ∑ x, ∑ y,
        Real.exp (-rate * (gluedGraph P).dist x y / L) *
          euclidLp μ 2 (fun z => euclidSite (euclidGrad f z) x) *
          euclidLp μ 2 (fun z => euclidSite (euclidGrad h z) y)

/-- P2:L2852–2858 as an abstract identity. The mixed derivative of the free energy of a mixture
in its two parameters, integrated over the unit square. The common part `J` need not be smooth
or bounded. -/
def DiskIncrement.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (σ b X₁ X₂ : ℝ),
    0 < b → 0 ≤ X₁ → 0 ≤ X₂ →
  ∀ (G : Bool → Bool → EuclidCoords ι d → ℝ) (J : EuclidCoords ι d → ℝ),
    (∀ t a, ContinuousOn (G t a) (diskDomain σ) ∧
      ∃ K : ℝ, ∀ z ∈ diskDomain σ, |G t a z| ≤ K) →
    AEStronglyMeasurable J (volume.restrict (diskDomain σ)) →
    (∀ t a, IntegrableOn (fun z => Real.exp (-b*(G t a z+J z))) (diskDomain σ) ∧
      0 < diskPartition σ b (fun z => G t a z+J z)) →
    (∀ z ∈ diskDomain σ, |G true true z - G true false z - G false true z + G false false z| ≤ X₁) →
    (∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      b * |euclidCov (diskLaw σ b (fun z => diskMix G u v z + J z))
        (fun z => (1-v)*(G true false z - G false false z) + v*(G true true z - G false true z))
        (fun z => (1-u)*(G false true z - G false false z) + u*(G true true z - G true false z))| ≤
          X₂) →
    let F := fun t a => Real.log (diskPartition σ b (fun z => G t a z+J z)) / b
    |(F true true - F false true) - (F true false - F false false)| ≤ X₁+X₂

/-- P2:L2827–2851, first half. The change of the coarse field on each grid: its derivative decays
away from the set B, and its difference between the grids is exponentially small. The number of
sites in B is polynomial in the range of the centres. Sources: `IncrementMatch` with fine margin
Ls/3, `HistoryIncrement`, `CentreAgreement`, agreement in `StepRegular`. -/
def MatchedChangeField.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∃ rate : ℝ, 0 < rate ∧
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
        CL * X.card * Real.exp (-4*rate*s) ∧
      ∀ (grid : Bool) (x : Glued P) (l : ℕ), (∀ y ∈ X, l ≤ (gluedGraph P).dist x y) →
        ‖euclidSite (euclidGrad (fun z => G true grid z - G false grid z) z) x‖ ≤
          CL * Real.exp (-4*rate*l/L)

/-- P2:L2842–2851, second half. The difference of the grids at a fixed endpoint: its derivative
is bounded, and exponentially small near B by a second difference inside the disk. The radius of
the disk is of order σ, hence the factor. Sources: `IncrementMatch` with one changed site and fine
margin Ls/4, `HistoryIncrement`. -/
def MatchedChangeGrid.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∃ rate : ℝ, 0 < rate ∧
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
    ∀ z ∈ diskDomain tests.σ, ∀ (t : Bool) (x : Glued P),
      let e := ‖euclidSite (euclidGrad (fun z => G t true z - G t false z) z) x‖
      e ≤ CL ∧
      ((∃ y ∈ gluedChange P j, 20*(gluedGraph P).dist x y ≤ L*s) →
        e ≤ CL*(1+tests.σ⁻¹)*Real.exp (-2*rate*s))

/-- P2:L2859–2873, e.clk.outinc: the estimate before the prefactor is absorbed in the threshold.
The sums over the graph use `GluedGraphGrowth`: near B the second derivative is small, elsewhere
half of the decay of the covariance is reserved. The case of an empty change is trivial. Sources:
all statements of this file. -/
def GluedIncrement.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∃ rate : ℝ, 0 < rate ∧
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
    ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 →
      IncrementMatch same tests.τ (CL*(1+j)^2*(1+tests.σ⁻¹)) (2*rate) s₀ (D.output θ)
        (D'.output θ)

end
end SigmaModel
