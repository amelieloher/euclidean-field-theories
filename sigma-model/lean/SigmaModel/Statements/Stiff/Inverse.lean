module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Statements.Euclid.Coupling
public import SigmaModel.Statements.Euclid.Inverse

/-!
# p.cpt.inverse, P2:L2500–2518, proof L2520–2586
The complex of weak tensor inverses uses EuclidSolves; no inverse is selected.
The modified-law tail is about the regular minimizer (P2:L2540).
-/

@[expose] public section

open MeasureTheory Filter SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal Matrix ContDiff Topology

namespace SigmaModel

noncomputable section

/-- The admissible radii are independent of the strength. The history and
centre-derivative constants may depend on the rules, which come after δ. -/
def ConditionalRadii (D : Tests) (τ₀ σ₀ : ℝ) : Prop :=
  0 < D.τ ∧ D.τ ≤ τ₀ ∧ 0 < D.σ ∧ D.σ ≤ σ₀ * D.τ ∧
  Real.sqrt D.δ ≤ D.τ^3 ∧ Real.sqrt (D.kpen * D.δ) ≤ D.σ / 8

/-- Hessian range in fine bonds, with no bound on the diagonal wall blocks. -/
def ConditionalRange {g : Grid} {d : ℕ} (a B : ℝ)
    (W : EuclidCoords g.X d → ℝ) : Prop :=
  ∃ H : g.X → g.X → ℝ,
    (∀ x y, 0 ≤ H x y ∧ H x y = H y x) ∧
    (∀ z x y (v w : Amb d),
      |∑ i, ∑ j, v i * euclidHess W z (x,i) (y,j) * w j| ≤ H x y * ‖v‖ * ‖w‖) ∧
    ∀ x, ∑ y, H x y * (siteDist x y : ℝ)^2 * Real.exp (a * siteDist x y / g.L) ≤ B

def ConditionalInverseBound {g : Grid} {d : ℕ} (b a C : ℝ)
    (W : EuclidCoords g.X d → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 7 →
    ∀ (p : ℝ≥0), 2 ≤ p →
    ∀ f : EuclidCoords g.X d → EuclidTensor g.X d j,
      (∀ y, MemLp (fun z => euclidBlock (f z) y) (p : ℝ≥0∞) (euclidLaw b W)) →
      ∃ u du, EuclidSolves b W f u du ∧
        ∀ x, MemLp (fun z => euclidBlock (u z) x) (p : ℝ≥0∞) (euclidLaw b W) ∧
          euclidLp (euclidLaw b W) p (fun z => euclidBlock (u z) x) ≤
            C * (g.L : ℝ)^2 *
              ∑ y, Real.exp (-a * (∑ k, (siteDist (x k) (y k) : ℝ)) / g.L) *
                euclidLp (euclidLaw b W) p (fun z => euclidBlock (f z) y)

/-- The coupling is fixed before any p, source or moving gauge.
P2:L2510–2515,L2574–2586. -/
def ConditionalCoupling {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (N : ℕ)
    (a CE : ℝ) (Cp cp : ℝ≥0 → ℝ) : Prop :=
  let W := D.W V E
  let Wm := D.WM V E N
  ∃ ν : Measure (EuclidCoords g.X d × EuclidCoords g.X d),
    IsProbabilityMeasure ν ∧ Bg.IsCoupling (euclidLaw D.b W) (euclidLaw D.b Wm) ν ∧
    ∀ p : ℝ≥0, 2 ≤ p →
      (∀ x, MemLp (fun z => euclidSite (z.2-z.1) x) (p : ℝ≥0∞) ν ∧
        euclidLp ν p (fun z => euclidSite (z.2-z.1) x) ≤ Cp p * Real.exp (-cp p * D.b)) ∧
      ∀ v : Variation g d, v.Valid D V E CE a →
        ∃ r dr rm drm,
          EuclidSolves (j := 1) D.b W
            (fun z A => euclidGrad (D.variationW V E none v) z (A 0)) r dr ∧
          EuclidSolves (j := 1) D.b Wm
            (fun z A => euclidGrad (D.variationW V E (some N) v) z (A 0)) rm drm ∧
          ∀ x,
            let Y := fun z => D.velocity V E v r z x
            let Ym := fun z => D.velocity V E v rm z x
            MemLp Y (p : ℝ≥0∞) (euclidLaw D.b W) ∧
            MemLp (fun z => Ym z.2 - Y z.1) (p : ℝ≥0∞) ν ∧
            euclidLp (euclidLaw D.b W) p Y +
              Real.exp (cp p * D.b) * euclidLp ν p (fun z => Ym z.2 - Y z.1) ≤
              Cp p * D.H a v.w x

/-- Main inverse estimates. The rate and inverse prefactor precede L and the
regularity constants, and the rate is at most half the rate a of the precision, since the
users apply the inverse with weights of rate a. CE bounds the first derivative of the chosen
frame. The wall cutoff itself is fixed in ConditionalData before the wall index.
P2:L2500–2518, L2540. -/
def ConditionalInverse.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ cstar Cstar : ℝ, 0 < cstar ∧ 2*cstar ≤ a ∧ 0 < Cstar ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → 8 ≤ L*csp →
  ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ CL cL : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
    0 < CL ∧ 0 < cL ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ (j : ℕ) (Ader : ℕ → ℝ) (Ch ch CE : ℝ),
    0 < Ch → 0 < ch → 0 < CE →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
  ∃ Cp cp : ℝ≥0 → ℝ, (∀ p, 0 < Cp p ∧ 0 < cp p) ∧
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
          ENNReal.ofReal (CL * Real.exp (-cL * D.b * u^2))) ∧
        ConditionalInverseBound D.b cstar Cstar Wn) ∧
      ∀ N ≥ N₀, ConditionalCoupling D V E N cstar CE Cp cp

/-- Convergence through eight external derivatives of the unnormalized spin
test integrals, on the enlarged chart. The area constant is the same for
all fields and tests at a fixed dimension and volume. Convexity of the approximations is
asked from some wall index on, which is what `ConditionalInverse` supplies.
P2:L2516–2517, L2564. -/
def ConditionalWallLimit.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ area : ℝ, 0 < area ∧
  ∀ (g : Grid) (D : ConditionalData g d) (c B a csp M' p Cc ac Ch ch vh : ℝ)
    (M Ader : ℕ → ℝ) (j : ℕ),
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    (∀ V ∈ chart (2*D.tests.τ), ∀ q : Config g.X (d+1),
      (∀ x, residualChord q (D.centres V) x ≤ 2*D.tests.σ) →
      q ∈ chart (D.tests.τ/2)) →
    ∀ V ∈ chart (2*D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
    (∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ < D.tests.τ/32) →
    (∀ z, ∀ x, ‖D.q V E z x‖ = 1) →
    (∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ ∀ m ≥ N₀, EuclidPotential (D.WM V E m) γ) →
    ∀ F : Config g.X (d+1) → ℝ,
      ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart Set.univ) →
      ∀ k : ℕ, k ≤ 8 → ∀ (I : Fin k → g.Y) (v : Fin k → Amb (d+1)),
        Tendsto (fun m : ℕ => jet (fun V' =>
          ∫ z, normalizedExtension F (D.q V' (D.localFrame V E V') z) *
            Real.exp (-D.b * D.family V E (some m) V' z)) V I v)
          atTop (𝓝 (area ^ Fintype.card g.X * jet (fun V' =>
            ∫ q in chart D.tests.τ, F q *
              g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V'
              ∂productUnif g.X (d+1)) V I v))

end
end SigmaModel
