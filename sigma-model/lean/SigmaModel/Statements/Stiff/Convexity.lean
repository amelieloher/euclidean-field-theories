module

public import SigmaModel.Statements.Stiff.Inverse

/-!
# p.cpt.inverse/convex, u.clk.wall, P2:L2521–2564.
The convexity and concentration estimate also treats the two interpolations
needed for the external agreement proof.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal ContDiff

namespace SigmaModel

noncomputable section

/-- P2:L2505–2506,L2523–2550. The regular minimizer is used for both laws. -/
def ConditionalConvexity.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ cstar Cstar : ℝ, 0 < cstar ∧ 0 < Cstar ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → 8 ≤ L*csp →
  ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ CL cL : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
    0 < CL ∧ 0 < cL ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ (j : ℕ) (Ader : ℕ → ℝ) (Ch ch : ℝ),
    0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∀ (g : Grid), g.L = L → ∀ (D : ConditionalData g d), D.φ = φ → D.tests = tests →
    D.trunc = trunc → D.radial = radial →
    D.wallCut = wallCut →
    HEq D.penCut penCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
    ∀ V ∈ chart (2*tests.τ),
    (∀ x, 3/4 < ‖g.predict φ D.incoming.K V x‖) ∧
    (∃ E : Frame d g.X, Stiff.IsFrame (D.pred V) E) ∧
    ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
    let W := D.W V E
    ∃ zstar : EuclidCoords g.X d, (∀ z, W zstar ≤ W z) ∧
      (∀ z, W z ≤ W zstar → z = zstar) ∧
      (∀ x, ‖euclidSite zstar x‖ ≤ CL * tests.τ^3 ∧
        ‖euclidSite zstar x‖ < tests.τ/64) ∧
      (∀ N : Option ℕ, (∀ m, N = some m → N₀ ≤ m) →
        let Wn := match N with | none => W | some m => D.WM V E m
        EuclidPotential Wn (cstar / (L : ℝ)^2) ∧ ConditionalRange cstar Cstar Wn ∧
        Integrable (fun z => Real.exp (-D.b * Wn z)) ∧ 0 < euclidPartition D.b Wn ∧
        IsProbabilityMeasure (euclidLaw D.b Wn) ∧
        (∀ x u, 0 ≤ u → euclidLaw D.b Wn {z | u < ‖euclidSite (z-zstar) x‖} ≤
          ENNReal.ofReal (CL * Real.exp (-cL * D.b * u^2))))

/-- P2:L2538–2557. Regular interpolation has an exponentially unlikely
truncation annulus despite its nonzero force at the origin. The modified
interpolation uses the interpolated centre coordinates within r. -/
def ConditionalInterpolation.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ trunc : PassProfile (1/32) (1/16), ∀ radial : PassProfile (1/4) (1/2),
  ∃ cstar Cstar : ℝ, 0 < cstar ∧ 0 < Cstar ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2), ∀ wallCut : PassProfile 1 2,
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ C c₁ : ℝ, 1 ≤ b₀ ∧ 0 < C ∧ 0 < c₁ ∧
  ∃ Cp : ℝ≥0 → ℝ, (∀ p, 0 < Cp p) ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
    ∀ V₀ ∈ chart (2*tests.τ), ∀ V₁ ∈ chart (2*tests.τ),
    ∀ E₀ E₁ : Frame d g.X, Stiff.IsFrame (D.pred V₀) E₀ → Stiff.IsFrame (D.pred V₁) E₁ →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ N : Option ℕ,
      let W := D.interpolate V₀ V₁ E₀ E₁ N t
      let μ := euclidLaw D.b W
      EuclidPotential W (cstar/(L : ℝ)^2) ∧ ConditionalRange cstar Cstar W ∧
      IsProbabilityMeasure μ ∧
      (∀ x, N = none → μ {z | tests.τ/32 < ‖euclidSite z x‖} ≤
        ENNReal.ofReal (C*Real.exp (-c₁*D.b*tests.τ^2))) ∧
      ∀ p₁ : ℝ≥0, 2 ≤ p₁ → ∀ x,
        MemLp (fun z => euclidSite z x) (p₁ : ℝ≥0∞) μ ∧
        euclidLp μ p₁ (fun z => euclidSite z x) ≤ Cp p₁ ∧
        ∀ m : ℕ, N = some m →
          let v := (1-t) • D.centreCoord V₀ E₀ x + t • D.centreCoord V₁ E₁ x
          let f := fun z => 1 + wallApprox tests wallCut m
            (radialChord radial (euclidSite z x) v)
          MemLp f (p₁ : ℝ≥0∞) μ ∧ euclidLp μ p₁ f ≤ Cp p₁*(1+D.b)

end
end SigmaModel
