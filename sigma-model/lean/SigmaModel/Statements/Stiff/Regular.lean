module

public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Defs.Drift.Map

/-!
# p.grad.regular, P2:L2594–2605, proof L2607–2737
Use the arbitrary finite-grid Gaussian map of Paper 1 with the actual Q.
The n-1 tangent directions are taken in the common pole chart.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff
open scoped Matrix ContDiff ENNReal

namespace SigmaModel

noncomputable section

/-- The exact regular output jets. The tensor-map error and the Schur error
use fixed absolute constants, including when sites repeat. -/
def RegularJetErrors {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (θ C rate : ℝ) (K' : Matrix g.Y g.Y ℝ) : Prop :=
  (∀ m : ℕ, m = 2 ∨ m = 4 ∨ m = 6 →
    ∀ (I : Fin m → g.Y) (v : Fin m → Amb d), (∀ k, ‖v k‖ ≤ 1) →
      |poleJet (fun V => θ * D.output θ V) I v -
        driftFiniteMap (g.Q D.φ) D.tensors D.b⁻¹ m I v| ≤
        C * D.b ^ (-((8 : ℝ) - m)/2 + 1/4) * Real.exp (-rate * diameter I)) ∧
  ∀ Y Z, |(θ • K' - GridSchur g D.φ D.incoming.K) Y Z| ≤
    C / D.b * Real.exp (-rate * siteDist Y Z)

/-- Nonempty derivatives are compared, since the normalization of area
adds a volume constant to the energy. P2:L2602–2604. -/
def RegularFreeEnergyError {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (θ C c rate : ℝ) : Prop :=
  ∀ V ∈ chart (2*D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
    ∀ m : ℕ, 1 ≤ m → m ≤ 7 →
      ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)), (∀ j, ‖v j‖ ≤ 1) →
        |jet (fun V' => θ * D.output θ V' - D.logIntegral V E none V') V I v| ≤
          C * Real.exp (-c*D.b - rate*diameter I)

/-- Regularity constants are selected in the increasing order m=4,...,8,
then the agreement bound and the exponent for order eight. The existential
vector contains a single bound for the four lowest derivatives. Each
output constant which uses wall derivatives is after the fixed rules.
P2:L2664–2668,L2695–2706. -/
def RegularEnergy.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ →
  ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ trunc : PassProfile (1/32) (1/16), ∀ radial : PassProfile (1/4) (1/2),
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → 4*csp < rate →
  ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → IsDyadic L → 8 ≤ L*csp →
  ∃ (M : ℕ → ℝ) (M' p CL : ℝ),
    (∀ m, 0 < M m) ∧ 0 < M' ∧ 0 < p ∧ 0 < CL ∧
  ∀ Cc ac : ℝ, 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ Cexp cexp : ℝ, 1 ≤ b₀ ∧ 0 < Cexp ∧ 0 < cexp ∧
  ∀ (g : Grid), g.L = L → ∀ (D : ConditionalData g d),
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 →
    D.outputRegular θ ∧
    ∃ K' : Matrix g.Y g.Y ℝ,
      StepRegular tests.τ csp (θ*D.b) M M' p (D.output θ) K' ∧
      K'.transpose = K' ∧ (∀ Y, ∑ Z, K' Y Z = 0) ∧
      RegularJetErrors D θ CL rate K' ∧ RegularFreeEnergyError D θ Cexp cexp rate

/-- P2:L2697–2706. The highest pure observation derivative is estimated on
the larger domain. This uses no ninth derivative of the incoming U. The exponent P depends on d
only. The bounds on L and on the radii keep the support of the wall inside the chart, as in
`RegularOutput` and `ConditionalWallLimit`. Without them the regular factor may tend to zero at a
field of the chart, and no such bound holds. The profiles are fixed as in `ConditionalInverse`,
which gives the convexity for the limit of the wall index. -/
def RegularNinthDerivative.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ P : ℕ, 0 < P ∧
  ∀ φ, IsBump φ → ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch → ∀ A : ℝ, 0 < A →
  ∃ b₀ C : ℝ, 1 ≤ b₀ ∧ 0 < C ∧
  ∀ (g : Grid), g.L = L → ∀ (D : ConditionalData g d) (θ : ℝ),
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    1/2 ≤ θ → θ ≤ 2 → D.outputRegular θ →
    (∀ V ∈ chart (2*tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      ∀ N : ℕ, ∀ x,
        let f := fun z => 1 + wallApprox D.tests D.wallCut N
            (radialChord D.radial (euclidSite z x) (D.centreCoord V E x))
        MemLp f 20 (euclidLaw D.b (D.WM V E N)) ∧
        euclidLp (euclidLaw D.b (D.WM V E N)) 20 f ≤ A*(1+D.b)) →
    ∀ V ∈ chart (2*tests.τ), ∀ (I : Fin 9 → g.Y) (v : Fin 9 → Amb (d+1)),
      (∀ j, ‖v j‖ ≤ 1) → |jet (fun V' => θ * D.output θ V') V I v| ≤ C * D.b^P

end
end SigmaModel
