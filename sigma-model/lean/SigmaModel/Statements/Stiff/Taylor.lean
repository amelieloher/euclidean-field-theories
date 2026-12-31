module

public import SigmaModel.Statements.Stiff.Inverse

/-!
# u.clk.taylor, u.clk.wall, P2:L2523–2564, L3122–3125
Mixed jets use ordered occurrences and the local shortest-rotation frame.
The origin estimates needed by Section 7 precede the moment recursion.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal ContDiff

namespace SigmaModel

noncomputable section

/-- Inserting a fine coordinate or a coarse ambient direction at a labelled
site. The other component of the direction is immaterial. -/
def conditionalJet {g : Grid} {d m : ℕ}
    (F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ)
    (V : Config g.Y (d+1)) (z : EuclidCoords g.X d)
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)) : ℝ :=
  iteratedFDeriv ℝ m (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
    normalizedExtension (fun V' => F V' p.2) p.1) (fun Y => (V Y : Amb (d+1)), z)
    (fun i => match I i with
      | .inl x => (0, fun c => if c.1 = x then (v i).1 c.2 else 0)
      | .inr Y => (Pi.single Y (v i).2, 0))

def conditionalRemainder {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (V' : Config g.Y (d+1))
    (z : EuclidCoords g.X d) : ℝ :=
  D.family V E none V' z - D.quad (D.localFrame V E V') (euclidSite z)

/-- P2:L2465,L2538,L2679–2682. Choose the second frame to agree with
short transport wherever the two predictions lie in a common cap.
The other sites, including antipodal pairs, have free orthonormal frames. -/
def ConditionalFrameTransport.Stmt : Prop :=
  ∀ (d : ℕ) (X : Type) (T : X → Amb (d+1)), (∀ x, ‖T x‖ = 1) →
    (∃ E : Frame d X, Stiff.IsFrame T E) ∧
    ∀ E : Frame d X, Stiff.IsFrame T E →
    ∀ (T' : X → Amb (d+1)) (A : Set X), (∀ x, ‖T' x‖ = 1) →
      (∀ x ∈ A, -1 < inner ℝ (T x) (T' x)) →
      ∃ E' : Frame d X, Stiff.IsFrame T' E' ∧
        ∀ x ∈ A, ∀ u, E' x u = transport (T x) (T' x) (E x u)

/-- P2:L2523–2536. The bound includes all truncated z, including the
transition annulus of the coordinate cutoff. -/
def ConditionalTaylor.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c B a : ℝ, 0 < c → 0 < B → 0 < a →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → 8 ≤ L*csp →
  ∀ M M' : ℝ, 0 < M → 0 < M' →
  ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ g : Grid, g.L = L → g.Legal →
    ∀ D : ConditionalData g d, IsBump D.φ → D.trunc = trunc →
    0 < D.tests.τ → D.tests.τ ≤ τ₀ → (D.tests.τ^2)⁻¹ ≤ D.b →
    D.Precision c B a → IsQuadratic c B csp D.incoming.K →
    ∀ p : ℝ, Pred.StepRegular D.tests.τ csp D.b (fun _ => M) M' p
      D.incoming.U D.incoming.K →
    ∀ V ∈ chart (2*D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      (∀ z x, ‖D.q V E z x‖ = 1) ∧
      (∀ z (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = D.q V E z x) →
        q ∈ chart (D.tests.τ/2) ∧ ∀ Y, 3/4 < ‖g.mean D.φ q Y‖) ∧
      ∀ z m, 1 ≤ m → m ≤ 4 →
        ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
          (∃ i, (I i).isLeft) → (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
          |conditionalJet (conditionalRemainder D V E) V z I v| ≤
            C * D.tests.τ^(4-m)*Real.exp (-rate*diameter (blockLabel g ∘ I))

/-- P2:L3122–3125, also used by Section 8 at arbitrarily small chords:
the regular minimum is cubic in the local chord majorant, with no b⁻¹ term. -/
def ConditionalLocalMinimum.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c B a csp : ℝ, 0 < c → 0 < B → 0 < a → 0 < csp →
  ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → 8 ≤ L*csp →
  ∀ trunc : PassProfile (1/32) (1/16), ∀ M M' : ℝ, 0 < M → 0 < M' →
  ∃ C rate τ₀ : ℝ, 0 < C ∧ 0 < rate ∧ 0 < τ₀ ∧
  ∀ g : Grid, g.L = L → g.Legal →
    ∀ D : ConditionalData g d, IsBump D.φ → D.trunc = trunc →
    0 < D.tests.τ → D.tests.τ ≤ τ₀ → (D.tests.τ^2)⁻¹ ≤ D.b →
    D.Precision c B a → IsQuadratic c B csp D.incoming.K →
    ∀ p : ℝ, Pred.StepRegular D.tests.τ csp D.b (fun _ => M) M' p
      D.incoming.U D.incoming.K →
    ∀ V ∈ chart (2*D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      ∀ zstar : EuclidCoords g.X d, (∀ z, D.W V E zstar ≤ D.W V E z) →
        ∀ x, ‖euclidSite zstar x‖ ≤ C * (g.majorant rate V x)^3

/-- P2:L2552–2562. All mixed wall derivatives through eight have moments
exponentially small in b at one field. The bounds on L and on the radii keep the spins in the
chart where the history is controlled, as in `ConditionalTaylor`; without them the bound is
false, `ConditionalWallDerivatives.not_stmt` for the former text. The separate penalty moment is
polynomial in b also in the interpolation. -/
def ConditionalWallDerivatives.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d →
  ∀ trunc : PassProfile (1/32) (1/16), ∀ radial : PassProfile (1/4) (1/2),
  ∀ c B a csp vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < csp → 0 < vh →
  ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → 8 ≤ L*csp →
  ∀ (M : ℕ → ℝ) (M' p Cc ac : ℝ), 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2), ∀ wallCut : PassProfile 1 2,
  ∀ (j : ℕ) (Ader : ℕ → ℝ) (Ch ch : ℝ), 0 < Ch → 0 < ch →
  ∀ γ range rate Ctail ctail : ℝ,
    0 < γ → 0 < range → 0 < rate → 0 < Ctail → 0 < ctail →
  ∀ p₁ : ℝ≥0, 2 ≤ p₁ →
  ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ V ∈ chart (2*tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
    ∀ N : ℕ, let W := D.WM V E N
      EuclidPotential W γ →
      ConditionalRange rate range W →
      ∀ zstar : EuclidCoords g.X d,
        (∀ z, D.W V E zstar ≤ D.W V E z) →
        (∀ x, ‖euclidSite zstar x-D.centreCoord V E x‖ ≤
          Real.sqrt (tests.kpen*tests.δ)/4) →
        (∀ x u, 0 ≤ u → euclidLaw D.b W
          {z | u < ‖euclidSite (z-zstar) x‖} ≤
            ENNReal.ofReal (Ctail*Real.exp (-ctail*D.b*u^2))) →
        (∀ x, euclidLp (euclidLaw D.b W) p₁ (fun z => 1 +
          wallApprox tests wallCut N
            (radialChord radial (euclidSite z x) (D.centreCoord V E x))) ≤ C*(1+D.b)) ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ 8 →
        ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
          (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
          let f := fun z => conditionalJet
            (fun V' => D.J V' (D.localFrame V E V') N) V z I v
          MemLp f (p₁ : ℝ≥0∞) (euclidLaw D.b W) ∧
          euclidLp (euclidLaw D.b W) p₁ f ≤
            C*Real.exp (-c₁*D.b - min rate (min a vh)*diameter (blockLabel g ∘ I)/16)

end
end SigmaModel
