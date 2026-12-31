module

public import SigmaModel.Defs.Grad.Lift
public import SigmaModel.Statements.Euclid.Covariance
public import SigmaModel.Statements.Stiff.Taylor
public import Mathlib.Analysis.Matrix.PosDef

/-!
# u.grad.localTaylor, u.grad.moments, l.grad.lift/regular, l.grad.lift/compact
P2:L3089–3188. Local Taylor jets retain a fine-coordinate derivative.
All moment estimates are uniform in the cutoff as it decreases, with the
strength threshold increased after the cutoff. The compact derivative uses
a joint law at each supplied V,w, which permits passage at cutoff zeros.
-/

@[expose] public section

open MeasureTheory Filter
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped ContDiff NNReal ENNReal Topology

namespace SigmaModel

noncomputable section

/-- The regular input from p.cpt.inverse and the regularity assumptions
of Section 6. Strong convexity is on the entire Euclidean coordinate space. -/
def GradRegularInput {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (M : ℕ → ℝ) (M' p a B γ csp : ℝ) (V : Config g.Y (d+1)) (E : Frame d g.X) : Prop :=
  g.Legal ∧ D.tests.Valid ∧ IsBump D.φ ∧
  Pred.StepRegular D.tests.τ csp D.b M M' p D.incoming.U D.incoming.K ∧
  D.Precision γ B a ∧ IsQuadratic γ B csp D.incoming.K ∧
  (D.tests.τ^2)⁻¹ ≤ D.b ∧
  (∀ Y, ∑ x, g.Q D.φ Y x = 1) ∧
  (∀ z, (∀ x, ‖D.q V E z x‖ = 1) ∧
    D.q V E z ∈ ambientChart (chart (D.tests.τ/2))) ∧
  (g.A D.φ D.incoming.K).PosDef ∧ Stiff.IsFrame (D.pred V) E ∧
  (∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖) ∧
  EuclidPotential (D.W V E) (γ/(g.L : ℝ)^2) ∧
  ConditionalInverseBound D.b a B (D.W V E)

/-- P2:L3120–3128, including the sharper zero-temperature minimum bound
required at P2:L3762. Repeated labels are allowed in the mixed jets.
The decay in the diameter and the agreement of jets need c_sp > 0 (P2:L3112). -/
def GradLocalTaylor.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp →
    ∃ α₀ c C τ₀ : ℝ, 0 < α₀ ∧ 0 < c ∧ 0 < C ∧ 0 < τ₀ ∧
    ∀ (α : ℝ), 0 < α → α ≤ α₀ →
    ∀ (r : ℝ≥0), 2 ≤ r →
    ∃ Cᵣ : ℝ, 0 < Cᵣ ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
      let μ := euclidLaw D.b (D.W V E)
      IsProbabilityMeasure μ ∧
      (∃ zstar : EuclidCoords g.X d, IsMinOn (D.W V E) Set.univ zstar ∧
        (∀ z, D.W V E z ≤ D.W V E zstar → z = zstar) ∧
        ∀ x, ‖euclidSite zstar x‖ ≤ C *
          edgeAverage α (Bg.ambientConfig V) (g.index x)^3) ∧
      (∀ x, MemLp (fun z => euclidSite z x) (r : ℝ≥0∞) μ ∧
        euclidLp μ r (fun z => euclidSite z x) ≤
          C * edgeAverage α (Bg.ambientConfig V) (g.index x)^3 +
          Cᵣ * D.b ^ (-(1/2 : ℝ))) ∧
      ∀ (j : ℕ), 1 ≤ j → j ≤ 3 → ∀ (I : Fin j → g.X ⊕ g.Y)
        (x : g.X), (∃ l, I l = Sum.inl x) →
        ∀ (v : Fin j → Amb d × Amb (d+1)), (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
        let decay := Real.exp (-c * diameter (Stiff.blockLabel g ∘ I))
        let l := localScale D α V x
        let J := fun z => conditionalJet (conditionalRemainder D V E) V z I v
        |J 0| ≤ C*l^(4-j)*decay ∧
        (j = 1 → |J 0| ≤ C * edgeAverage α (Bg.ambientConfig V) (g.index x)^3) ∧
        MemLp J (r : ℝ≥0∞) μ ∧ euclidLp μ r J ≤ Cᵣ*l^(4-j)*decay

/-- P2:L3096–3103, L3131–3139. The compression of the covariance has two
tangent projections, in the displayed order. Unit ambient tests retain all entries. -/
def GradCoordinateMoments.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp ε : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp → 0 < ε →
    ∃ α₀ τ₀ C : ℝ, 0 < α₀ ∧ 0 < τ₀ ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
      let μ := euclidLaw D.b (D.W V E)
      (∀ x, MemLp (fun z => euclidSite z x) 2 μ ∧
        ‖∫ z, euclidSite z x ∂μ‖ ≤ C * localScale D α V x ^ 3) ∧
      ∀ x y (u s : Amb (d+1)), ‖u‖ ≤ 1 → ‖s‖ ≤ 1 →
        |(∫ z, inner ℝ u (E x (euclidSite z x)) *
          inner ℝ s (E y (euclidSite z y)) ∂μ) -
          D.b⁻¹ * g.C D.φ D.incoming.K x y *
            inner ℝ u (Bg.spinProj (D.pred V x) (Bg.spinProj (D.pred V y) s))| ≤
          C*Real.exp (ε * siteDist (g.index x) (g.index y)) * localScale D α V x^4

/-- P2:L3092–3095 and L3141–3182. The weak response r and its velocity
are measured in the actual regular coordinate law. Test functions are smooth
on the chart containing the entire truncated support. -/
def GradRegularLift.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp ε : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp → 0 < ε →
    ∃ α₀ τ₀ C : ℝ, 0 < α₀ ∧ 0 < τ₀ ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ (r : ℝ≥0), 2 ≤ r → ∃ Cᵣ : ℝ, 0 < Cᵣ ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L →
      D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
    ∀ (w : g.Y → Amb (d+1)), Tangent V w →
      let μ := euclidLaw D.b (D.W V E)
      ∃ u : EuclidCoords g.X d → EuclidCoords g.X d, Measurable u ∧
        IsResponse D V E w u ∧
        let v := liftVelocity D V E w u
        (∀ x, Measurable (fun z => v z x) ∧ MemLp (fun z => v z x) (r : ℝ≥0∞) μ ∧
          (∀ᵐ z ∂μ, inner ℝ (D.q V E z x) (v z x) = 0) ∧
          let l := localScale D α V x
          let t := edgeAverage α (generator V w) (g.index x)
          MemLp (fun z => euclidSite (u z) x) (r : ℝ≥0∞) μ ∧
          ‖∫ z, euclidSite (u z) x ∂μ‖ ≤ C*l^2*t ∧
          euclidLp μ r (fun z => euclidSite (u z) x) ≤ Cᵣ*l*t ∧
          euclidLp μ r (fun z => v z x - meanGenerator D V w x (D.q V E z x)) ≤
            Cᵣ*l*t) ∧
        ∀ F : Config g.X (d+1) → ℝ,
          ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart τ)) →
          let avg := fun V' => ∫ z, normalizedExtension F (D.q V' (D.localFrame V E V') z)
            ∂euclidLaw D.b (D.family V E none V')
          Integrable (fun z => fderiv ℝ (normalizedExtension F) (D.q V E z) (v z)) μ ∧
          derivative avg V w =
            ∫ z, fderiv ℝ (normalizedExtension F) (D.q V E z) (v z) ∂μ

/-- P2:L3184–3188. A probability joint law retains the regular coordinate
marginal and the compact spin marginal, and velocities are tangent.
This is the conclusion of the wall approximation argument for a supplied lift. -/
def GradCompactCoupling {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (w : g.Y → Amb (d+1))
    (u : EuclidCoords g.X d → EuclidCoords g.X d) (a B c : ℝ)
    (ν : Measure (EuclidCoords g.X d × SpinVelocity g d)) : Prop :=
  IsProbabilityMeasure ν ∧ ν.map Prod.fst = euclidLaw D.b (D.W V E) ∧
  ν.map (fun z => z.2.1) = compactResidual D V ∧
  (∀ᵐ z ∂ν, Tangent z.2.1 z.2.2) ∧
  (∀ x,
    MemLp (fun z => z.2.2 x) 2 ν ∧
    MemLp (fun z => (z.2.1 x : Amb (d+1)) - D.q V E z.1 x) 2 ν ∧
    MemLp (fun z => z.2.2 x-liftVelocity D V E w u z.1 x) 2 ν ∧
    MemLp (fun z => liftVelocity D V E w u z x) 4 (euclidLaw D.b (D.W V E)) ∧
    euclidLp ν 2 (fun z => (z.2.1 x : Amb (d+1)) - D.q V E z.1 x) ≤
      B*Real.exp (-c*D.b) ∧
    euclidLp ν 2 (fun z => z.2.2 x-liftVelocity D V E w u z.1 x) ≤
      B*Real.exp (-c*D.b)*D.H a w x ∧
    euclidLp (euclidLaw D.b (D.W V E)) 4 (fun z => liftVelocity D V E w u z x) ≤
      B*D.H a w x) ∧
  ∀ F : Config g.X (d+1) → ℝ,
    ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart D.tests.τ)) →
    Integrable (fun z => derivative F z.2.1 z.2.2) ν ∧
    derivative (fun V' => ∫ q, F q ∂compactResidual D V') V w =
      ∫ z, derivative F z.2.1 z.2.2 ∂ν

/-- The frame rule satisfies the Stiff moving-gauge hypotheses at every reduced
prediction rate, with one constant. The users choose the rate: it has to be the rate of
the wall coupling. `Variation.Valid` reads H at twice the rate. P2:L3079–3084,L3184. -/
def GradFrameRule.Stmt : Prop :=
  ∀ a B : ℝ, 0 < a → 0 < B →
    ∃ C : ℝ, 0 < C ∧
    ∀ a' : ℝ, 0 < a' → 2*a' ≤ a →
    ∀ (g : Grid) (d : ℕ) (D : ConditionalData g d),
      g.Legal → g.PredictionBound D.φ D.incoming.K a B →
      ∀ V : Config g.Y (d+1), (∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖) →
      ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      ∀ w : g.Y → Amb (d+1), Tangent V w →
      (gradVariation D V E w).Valid D V E C a' ∧
      ∀ x, Bg.SpinSkew (frameVelocity D V w x) ∧
        frameVelocity D V w x (D.pred V x) = dotT D V w x ∧
        ‖meanGenerator D V w x‖ ≤ C * D.H a' w x

/-- P2:L2516–2517,L3188. The normalized limit needs convexity only
eventually in the wall index, and positivity of the limiting mass.
This is the order-zero and first derivative part of ConditionalWallLimit
after division by the partition function. The coordinate chart lies in
chart (τ/2), since `compactResidual` is cut to chart τ and the Euclidean laws are not. -/
def GradNormalizedWallLimit.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∀ (g : Grid) (D : ConditionalData g d)
      (c B a csp M' p Cc ac Ch ch vh : ℝ) (M Ader : ℕ → ℝ) (j : ℕ),
      D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ →
    ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      (∀ x, ‖(D.centres V x : Amb (d+1))-D.pred V x‖+2*D.tests.σ < D.tests.τ/32) →
      (∀ z, (∀ x, ‖D.q V E z x‖ = 1) ∧
        D.q V E z ∈ ambientChart (chart (D.tests.τ/2))) →
      (∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ ∀ m ≥ N₀, EuclidPotential (D.WM V E m) γ) →
      0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V →
    ∀ F : Config g.X (d+1) → ℝ,
      ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart Set.univ) →
      ∀ k : ℕ, k ≤ 1 → ∀ (I : Fin k → g.Y) (v : Fin k → Amb (d+1)),
        Tendsto (fun m : ℕ => jet (fun V' =>
          ∫ z, normalizedExtension F (D.q V' (D.localFrame V E V') z)
            ∂euclidLaw D.b (D.family V E (some m) V')) V I v) atTop
          (𝓝 (jet (fun V' => ∫ q, F q ∂compactResidual D V') V I v))

/-- P2:L3104,L3184–3188. The joint laws of all coordinates and velocities
are tight at fixed volume. Stiff supplies the wall coupling uniformly in N,
and the normalized differentiated limit follows from ConditionalWallLimit.
The fine chart margin of the coordinate chart is a hypothesis (P2:L3188). -/
def GradCompactLift.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ trunc : PassProfile (1/32) (1/16),
    ∀ a CE : ℝ, 0 < a → 0 < CE →
    ∀ Cp cp : ℝ≥0 → ℝ, (∀ p, 0 < Cp p ∧ 0 < cp p) →
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ (g : Grid) (D : ConditionalData g d) (c₁ B₁ a₁ csp M' p Cc ac Ch ch vh : ℝ)
      (M Ader : ℕ → ℝ) (j : ℕ),
      D.trunc = trunc → D.Input c₁ B₁ a₁ csp M' p Cc ac Ch ch vh M Ader j →
    ∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ →
    ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      (∀ x, ‖(D.centres V x : Amb (d+1))-D.pred V x‖+2*D.tests.σ < D.tests.τ/32) →
      (∀ z, (∀ x, ‖D.q V E z x‖ = 1) ∧
        D.q V E z ∈ ambientChart (chart (D.tests.τ/2))) →
      (∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ ∀ m ≥ N₀, EuclidPotential (D.WM V E m) γ) →
      (0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V) →
      (∃ N₀, ∀ N ≥ N₀, ConditionalCoupling D V E N a CE Cp cp) →
    ∀ w : g.Y → Amb (d+1), Tangent V w →
      (gradVariation D V E w).Valid D V E CE a →
    ∀ u, Measurable u → IsResponse D V E w u →
      ∃ ν : Measure (EuclidCoords g.X d × SpinVelocity g d),
        GradCompactCoupling D V E w u a B c ν

/-- P2:L3104 and L3186–3188. The compact L² comparison used by the
calibration lemma is evaluated in the very same joint coupling. -/
def GradCompactVelocityBound.Stmt : Prop :=
  ∀ (g : Grid) (d : ℕ) (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (w : g.Y → Amb (d+1))
    (u : EuclidCoords g.X d → EuclidCoords g.X d) (ν : Measure
      (EuclidCoords g.X d × SpinVelocity g d)) (a B c α C : ℝ),
      0 < a → 0 < B → 0 < c → 0 < C →
      GradCompactCoupling D V E w u a B c ν →
      (∀ x, ‖meanGenerator D V w x‖ ≤ B*D.H a w x) →
      (∀ x, MemLp (fun z => liftVelocity D V E w u z x -
        meanGenerator D V w x (D.q V E z x)) 2 (euclidLaw D.b (D.W V E)) ∧
        euclidLp (euclidLaw D.b (D.W V E)) 2
          (fun z => liftVelocity D V E w u z x -
            meanGenerator D V w x (D.q V E z x)) ≤
          C*localScale D α V x*edgeAverage α (generator V w) (g.index x)) →
      ∀ x, MemLp (fun z => z.2.2 x -
        meanGenerator D V w x (z.2.1 x : Amb (d+1))) 2 ν ∧
        euclidLp ν 2 (fun z => z.2.2 x -
          meanGenerator D V w x (z.2.1 x : Amb (d+1))) ≤
        C*localScale D α V x*edgeAverage α (generator V w) (g.index x) +
          (B+B^2)*Real.exp (-c*D.b)*D.H a w x

end
end SigmaModel




