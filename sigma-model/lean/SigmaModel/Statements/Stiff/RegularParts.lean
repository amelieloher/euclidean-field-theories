module

public import SigmaModel.Defs.Stiff.Expansion
public import SigmaModel.Statements.Stiff.Taylor
public import SigmaModel.Statements.Stiff.Regular

/-!
# p.grad.regular, division of the proof P2:L2607–2737
Steps 1 and 3: smoothness of the output, the potential as a family with parameters, its
derivatives, and the comparison of the two free energies through order seven.
All statements concern one conditional step. The rates come before the side, the other
constants of this file after the tests.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ContDiff Matrix

namespace SigmaModel

noncomputable section

/-- P2:L2481, L2697 and L2382. The regular integral has its support inside the smaller chart, so
it is smooth and positive on the chart of size 2τ, also at the zeros of the outgoing cutoff. It
is invariant under rotations, hence has a scalar Hessian with zero row sums. Sources:
`CompactCentreEstimates`, `CutScalarHessian`. -/
def RegularOutput.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ csp : ℝ, 0 < csp →
  ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d, D.φ = φ → D.tests = tests →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    (∀ V ∈ chart (2*tests.τ),
      (∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*tests.σ < tests.τ/32) ∧
      ∀ q : Config g.X (d+1), (∀ x, residualChord q (D.centres V) x ≤ 2*tests.σ) →
        q ∈ chart (tests.τ/2) ∧ ∀ Y, 1/2 < ‖g.mean φ q Y‖) ∧
    ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 →
      D.outputRegular θ ∧
      (∀ r : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1), ∀ V ∈ chart (2*tests.τ),
        D.output θ (rotConfig r V) = D.output θ V) ∧
      ∃ K' : Matrix g.Y g.Y ℝ, IsScalarHessian (D.output θ) K' ∧
        K'.transpose = K' ∧ ∀ Y, ∑ Z, K' Y Z = 0

/-- P2:L2465, L2610, L2643. Near any field of the chart the potentials form a family in the
sense of `EuclidFamily`, with the frames of short transport, so that the statements on response
trees and cumulants apply. The two last clauses identify the derivatives used there with
`conditionalJet` and `jet`. Sources: `ConditionalInverse` at all nearby fields,
`ConditionalTaylor`. -/
def RegularFamily.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ cstar : ℝ, 0 < cstar ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ V ∈ chart (2*tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
    ∀ N : Option ℕ, (∀ m, N = some m → N₀ ≤ m) →
      (∃ U : Set (g.Y × Fin (d+1) → ℝ), fieldCoord V ∈ U ∧
        EuclidFamily U (D.ambientFamily V E N) (cstar/(L : ℝ)^2)) ∧
      (∀ (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)) z,
        euclidJet (D.ambientFamily V E N) J C (fieldCoord V) z =
          conditionalJet (D.family V E N) V z
            (fun i : Fin (mixedLabels J C).length => ((mixedLabels J C).get i).1)
            (fun i => ((mixedLabels J C).get i).2)) ∧
      ∀ (m : ℕ) (label : Fin m → g.Y × Fin (d+1)),
        euclidParamPartial (fun θ => euclidFreeEnergy D.b (D.ambientFamily V E N θ))
            (List.ofFn label) (fieldCoord V) =
          jet (D.logIntegral V E N) V (fun i => (label i).1)
            (fun i => EuclideanSpace.single (label i).2 1)

/-- P2:L2643–2646 in the crude form needed for Step 3. Pure derivatives in the coarse field
grow quadratically in the coordinates because the frames move in the quadratic term; the bound is
uniform in the volume. Sources: `StepRegular` through order eight, `ConditionalData.Precision`. -/
def RegularDerivatives.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∃ C : ℝ, 0 < C ∧
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ V ∈ chart (2*tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
    ∀ z : EuclidCoords g.X d, ∀ m : ℕ, m ≤ 7 →
    ∀ (I : Fin (m+1) → g.X ⊕ g.Y) (v : Fin (m+1) → Amb d × Amb (d+1)),
      (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
      |conditionalJet (D.family V E none) V z I v| ≤
        C * (1 + ∑ x, Real.exp (-rate * siteDist (blockLabel g (I 0)) (g.index x)) *
          ‖euclidSite z x‖^2) * Real.exp (-rate * diameter (blockLabel g ∘ I))

/-- P2:L2670–2677. The free energies with and without history, penalty and wall. The moments
of the difference are taken on the coupling of `ConditionalInverse`; `EuclidCumulantCompare`
and `EuclidLogCumulants` absorb the powers of b, and `EuclidLogTree` for each of the two free
energies gives the decay after an interpolation. Uniform in the wall index. Sources also:
`RegularFamily`, `RegularDerivatives`, `ConditionalWallDerivatives`. -/
def RegularWallFreeEnergy.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ C c₁ : ℝ, 1 ≤ b₀ ∧ 0 < C ∧ 0 < c₁ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ V ∈ chart (2*tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
    ∀ N ≥ N₀, ∀ m : ℕ, 1 ≤ m → m ≤ 7 →
    ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) →
      |jet (D.logIntegral V E (some N)) V I v - jet (D.logIntegral V E none) V I v| ≤
        C * Real.exp (-c₁*D.b - rate*diameter I)

/-- P2:L2602–2604, L2697. The limit of the wall index in `RegularWallFreeEnergy`. The limit of
the unnormalised integrals is `ConditionalWallLimit` with constant test; the support condition
there and the positive limit are in `RegularOutput`. The area constant has no derivative. -/
def RegularFreeEnergy.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ rate₀ : ℝ, 0 < rate₀ ∧
  ∀ rate : ℝ, 0 < rate → rate ≤ rate₀ →
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ C c₁ : ℝ, 1 ≤ b₀ ∧ 0 < C ∧ 0 < c₁ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → RegularFreeEnergyError D θ C c₁ rate

end
end SigmaModel
