module

public import SigmaModel.Statements.Stiff.RegularJets
public import SigmaModel.Statements.Stiff.Convexity

/-!
# p.grad.regular: locality of the output energy
P2:L2679–2694. The derivatives through order seven of the output energy at two coarse fields which
agree on a ball. The size bounds do not give this, since two such fields need not be joined by a
path in the chart; the potentials are interpolated instead. The other statements of this file are
the parts of the proof.
-/

@[expose] public section

open MeasureTheory Filter SigmaModel.Compact SigmaModel.Stiff
open scoped ContDiff ENNReal NNReal Topology

namespace SigmaModel

noncomputable section

/-- P2:L2679–2694. The output energy at two fields of the chart of size 3τ/2 which agree on a ball
of radius l about one label. The bound is linear in the incoming agreement constant M', and its
constant depends neither on M' nor on the radii. The profiles of D do not enter the output. -/
def RegularOutputLocality.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∃ crate : ℝ, 0 < crate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ k, 0 < M k) →
  ∃ K : ℝ, 0 < K ∧
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → D.outputRegular θ →
    ∀ V ∈ chart (3*tests.τ/2), ∀ V' ∈ chart (3*tests.τ/2), ∀ m, 1 ≤ m → m ≤ 7 →
    ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) →
    ∀ i l, (∀ Y, siteDist Y (I i) ≤ l → V Y = V' Y) →
    |jet (D.output θ) V I v - jet (D.output θ) V' I v| ≤ K*(1+M') * Real.exp (-crate*l)

/-- P2:L2538–2546, L2679–2682. The interpolated potentials form a family with parameters near the
whole interval of the interpolation. At both ends the derivatives in the common increment are those
of the free energies of the two fields, with either choice of the wall index. Source:
`ConditionalInterpolation` at all nearby fields; the lower Hessian bound is halved outside the
interval, where the neighbourhood depends on the volume. -/
def PairFamily.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ cstar Cstar : ℝ, 0 < cstar ∧ 0 < Cstar ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ V₀ ∈ chart (2*tests.τ), ∀ V₁ ∈ chart (2*tests.τ),
    ∀ E₀ E₁ : Frame d g.X, Stiff.IsFrame (D.pred V₀) E₀ → Stiff.IsFrame (D.pred V₁) E₁ →
    ∀ N : Option ℕ, let W := D.pairFamily V₀ V₁ E₀ E₁ N
      (∃ U : Set (PairLabel g d → ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, pairPoint g d t ∈ U) ∧
        EuclidFamily U W (cstar/(L : ℝ)^2)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, W (pairPoint g d t) = D.interpolate V₀ V₁ E₀ E₁ N t ∧
        ConditionalRange cstar Cstar (W (pairPoint g d t))) ∧
      ContDiffAt ℝ ∞ (normalizedExtension (D.logIntegral V₀ E₀ N))
        (fun Y => (V₀ Y : Amb (d+1))) ∧
      ContDiffAt ℝ ∞ (normalizedExtension (D.logIntegral V₁ E₁ N))
        (fun Y => (V₁ Y : Amb (d+1))) ∧
      ∀ (m : ℕ) (label : Fin m → g.Y × Fin (d+1)),
        let F := fun t => euclidParamPartial (fun θ => euclidFreeEnergy D.b (W θ))
          (List.ofFn fun k => some (label k)) (pairPoint g d t)
        F 0 = jet (D.logIntegral V₀ E₀ N) V₀ (fun i => (label i).1)
          (fun i => EuclideanSpace.single (label i).2 1) ∧
        F 1 = jet (D.logIntegral V₁ E₁ N) V₁ (fun i => (label i).1)
          (fun i => EuclideanSpace.single (label i).2 1)

/-- P2:L2690–2691 for the regular interpolation. The coordinates are small and the derivatives of
the cutoff are absorbed by the tail, so the constant precedes M', the centre constants and the
radii. Sources: `RegularPotentialJets`, `RegularPotentialDifference`,
`ConditionalInterpolation`. -/
def RegularPairMoments.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) → ∀ p₁ : ℝ≥0, 2 ≤ p₁ →
  ∃ K : ℝ, 0 < K ∧
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ V₀ ∈ chart (2*tests.τ), ∀ V₁ ∈ chart (2*tests.τ),
    ∀ E₀ E₁ : Frame d g.X, Stiff.IsFrame (D.pred V₀) E₀ → Stiff.IsFrame (D.pred V₁) E₁ →
    D.MatchedFrames V₀ V₁ E₀ E₁ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      PairJetBounds V₀ V₁ (D.pairFamily V₀ V₁ E₀ E₁ none) t
        (euclidLaw D.b (D.interpolate V₀ V₁ E₀ E₁ none t)) p₁ K (K*(1+M')) rate

/-- P2:L2690–2693 for the penalty and the wall. The derivative in the interpolation contains the
difference of the two centre coordinates or one of its derivatives. The centres depend on the
blocks within distance j only, and the frames decay at the rate a. The derivatives of the wall are
polynomials in the wall itself and in the coordinates, uniformly in the wall index. Source:
`ConditionalInterpolation`, `FrameFieldDifference`, `CompactCentreEstimates`. -/
def PenaltyPairMoments.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) → ∀ p₁ : ℝ≥0, 2 ≤ p₁ →
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ (b₀ C : ℝ) (P : ℕ), 1 ≤ b₀ ∧ 0 < C ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ V₀ ∈ chart (2*tests.τ), ∀ V₁ ∈ chart (2*tests.τ),
    ∀ E₀ E₁ : Frame d g.X, Stiff.IsFrame (D.pred V₀) E₀ → Stiff.IsFrame (D.pred V₁) E₁ →
    D.MatchedFrames V₀ V₁ E₀ E₁ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ N : ℕ,
      PairJetBounds V₀ V₁ (D.pairPenalty V₀ V₁ E₀ E₁ N) t
        (euclidLaw D.b (D.interpolate V₀ V₁ E₀ E₁ (some N) t)) p₁ (C*D.b^P) (C*D.b^P) rate

/-- P2:L2690–2693 for the whole modified interpolation: the regular part, the history with
`SpinLiftJets` and `SpinLiftDifference` at F = log Z, and `PenaltyPairMoments`. All constants may
depend on the rules here, and the power of b is arbitrary. -/
def ModifiedPairMoments.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) → ∀ p₁ : ℝ≥0, 2 ≤ p₁ →
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ (b₀ C : ℝ) (P : ℕ), 1 ≤ b₀ ∧ 0 < C ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ V₀ ∈ chart (2*tests.τ), ∀ V₁ ∈ chart (2*tests.τ),
    ∀ E₀ E₁ : Frame d g.X, Stiff.IsFrame (D.pred V₀) E₀ → Stiff.IsFrame (D.pred V₁) E₁ →
    D.MatchedFrames V₀ V₁ E₀ E₁ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ N : ℕ,
      PairJetBounds V₀ V₁ (D.pairFamily V₀ V₁ E₀ E₁ (some N)) t
        (euclidLaw D.b (D.interpolate V₀ V₁ E₀ E₁ (some N) t)) p₁ (C*D.b^P) (C*D.b^P) rate

/-- P2:L2692–2694. The free energies at two fields, after the integral over the interpolation. The
regular bound is linear in M' with a constant before the radii; the modified bound is uniform in
the wall index and may lose a power of b. Matched frames are supplied. Sources: `PairFamily`,
`RegularPairMoments`, `ModifiedPairMoments`, `EuclidMarkedResponse`,
`ConditionalFrameTransport`. -/
def PairFreeEnergy.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∃ K : ℝ, 0 < K ∧
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ (b₀ C : ℝ) (P : ℕ), 1 ≤ b₀ ∧ 0 < C ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ V₀ ∈ chart (2*tests.τ), ∀ V₁ ∈ chart (2*tests.τ),
    ∃ E₀ E₁ : Frame d g.X, Stiff.IsFrame (D.pred V₀) E₀ ∧ Stiff.IsFrame (D.pred V₁) E₁ ∧
      ContDiffAt ℝ ∞ (normalizedExtension (D.logIntegral V₀ E₀ none))
        (fun Y => (V₀ Y : Amb (d+1))) ∧
      ContDiffAt ℝ ∞ (normalizedExtension (D.logIntegral V₁ E₁ none))
        (fun Y => (V₁ Y : Amb (d+1))) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ 7 → ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)),
        (∀ i, ‖v i‖ ≤ 1) → ∀ i,
        |jet (D.logIntegral V₁ E₁ none) V₁ I v - jet (D.logIntegral V₀ E₀ none) V₀ I v| ≤
          K*(1+M') * Real.exp (-rate * changedDist V₀ V₁ (I i)) ∧
        ∀ N : ℕ, |jet (D.logIntegral V₁ E₁ (some N)) V₁ I v -
            jet (D.logIntegral V₀ E₀ (some N)) V₀ I v| ≤
          C * D.b^P * Real.exp (-rate * changedDist V₀ V₁ (I i))

/-- P2:L2602–2604, L2697. The derivatives of the modified free energies tend to those of the
output energy. -/
def OutputJetLimit.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 →
    ∀ V ∈ chart (2*tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
    ∀ m : ℕ, 1 ≤ m → m ≤ 8 → ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)),
      Tendsto (fun N => jet (D.logIntegral V E (some N)) V I v) atTop
        (𝓝 (jet (fun V' => θ * D.output θ V') V I v))

end
end SigmaModel
