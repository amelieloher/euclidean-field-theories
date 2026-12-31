module

public import SigmaModel.Defs.Point.Range
public import SigmaModel.Defs.Dynamics
public import SigmaModel.Defs.Plane
public import SigmaModel.Statements.Model.Semigroup

/-!
# x.s1719.diffusion and u.s1719.corr-limit

Use the stationary path already defined in `IsLangevin` for L225–L226 and L458–L463.
For the torus-to-plane limit use the free-boundary heat equation on a square, as in survey §3.3.
The printed limit argument is at L7458–L7463, L7490–L7491 and L7769–L7774.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology InnerProductSpace

namespace SigmaModel

universe u

/-- x.s1719.diffusion, L225–L226, L458–L463. Use the two-entry list in
`IsLangevin.law` and `ModelHeatSemigroup.Stmt` for the terminal constant.
All continuous tests on the finite spin space are bounded, so their path products
are integrable by `IsLangevin.measurable`. This includes the harmonic coordinates. -/
def PointTwoTime.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ β : ℝ, 0 < β →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
    ∀ (F G : C(Config (Site R R) n, ℂ)) (t : ℝ≥0),
      let μ := torusLaw β R R n
      (∫ o, star (G (q 0 o)) * F (q t o) ∂P) =
        ⟪ContinuousMap.toLp (E := ℂ) 2 μ ℂ G,
          heat μ t (ContinuousMap.toLp (E := ℂ) 2 μ ℂ F)⟫_ℂ

/-- u.s1719.corr-limit, L7400, L7458–L7463 and survey §3.3, density comparison.
Use `Bg.CondLawDisintegration.Stmt`: each conditional density differs from the free
square density by a uniformly bounded number of crossing bond factors per boundary site.
The measure inequality supplies integrability for lifting square functions to the ambient law. -/
def PointFreeMarginal.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    Bg.IsGibbsLaw β μ →
    ∀ (o : Site t w) (m : ℕ),
      let I := square o m
      μ.map I.restrict ≤ ENNReal.ofReal (Real.exp (C * β * m)) • rangeFreeLaw β I

/-- u.s1719.corr-limit, survey §3.3, step 2 (Gibbs law L239–L246 and graph L216–L225).
A free-box generator vector lifts to the ambient generator with the crossing-bond drift.
Test the free-box weak equation against the conditional density ratio times the restricted
test, using the closed gradient product rule. This supplies the generator identity for
Duhamel directly in the form domain. `PointFreeMarginal.Stmt` gives square-integrable lifts. -/
def PointFreeGenerator.Stmt : Prop :=
  ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      Bg.IsGibbsLaw β μ → ∀ (o : Site t w) (m : ℕ),
      let I := square o m
      let ν := rangeFreeLaw (n := n) β I
      ∀ (f h : FunL2 ν) (d : FormL2 ν),
        WithLp.toLp 2 (f, d) ∈ gradGraph ν → Bg.GraphAdjoint (gradGraph ν) d h →
        ∃ u v : FunL2 μ,
          (u =ᵐ[μ] fun q => f (I.restrict q)) ∧
          (v =ᵐ[μ] fun q => h (I.restrict q) - (β : ℂ) * ∑ x : I, ∑ k : Fin n,
            ((Bg.exteriorField I q x k : ℝ) : ℂ) * d (I.restrict q, x) k) ∧
          Bg.Spectrum.IsGenerator (gradGraph μ) u v

/-- u.s1719.corr-limit, L7458–L7463, L7490–L7491, scalar approximation of survey §3.3.
Use `PointFreeGenerator.Stmt`, `RangeHeatOffSupport.Stmt` at large α and
`Bg.SpectrumDuhamel.Stmt`. For a square of side `m` and collar of order `m`,
choose α growing logarithmically in `m` to beat the density comparison.
Finiteness of the lifted heat follows from the marginal dominance.
The error is uniform in the ambient process and on a compact time interval. -/
def PointFreeHeatApprox.Stmt : Prop :=
  ∀ (β T κ : ℝ), 0 < β → 0 < T → 0 < κ →
    ∃ ε : ℕ → ℝ, (∀ m, 0 ≤ ε m) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ], Bg.IsGibbsLaw β μ →
    ∀ (o : Site t w) (m : ℕ), (t = 0 ∨ m + 2 ≤ t) → (w = 0 ∨ m + 2 ≤ w) →
    let I := square o m
    ∀ (A : Finset (Site t w)), RangeCollar A I (κ * m) →
    ∀ (f : FunL2 μ) (fI : FunL2 (rangeFreeLaw (n := n) β I)), RangeSupported A f →
      (f =ᵐ[μ] fun q => fI (I.restrict q)) →
      ∀ (τ : ℝ), 0 ≤ τ → τ ≤ T →
        ∃ v : FunL2 μ, (v =ᵐ[μ] fun q => heat (rangeFreeLaw β I) τ fI (I.restrict q)) ∧
          ‖heat μ τ f - v‖ ≤ ε m * ‖fI‖

/-- u.s1719.corr-limit, L7458–L7463, L7769–L7774 and survey §3.3.
The paper argues with total variation on a fixed square. The proof uses
`PointFreeHeatApprox.Stmt`, bounds of the marginal densities, and weak convergence on
continuous tests, which are dense in the L² space of the free square.
The free law on the square is the same on the plane and each sufficiently large torus.
All observables are bounded measurable local functions. The L² classes used below
are supplied for every legal period, including ones where the initial patch wraps. -/
def PointLocalHeatLimit.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (β : ℝ), 0 < β →
    ∀ (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ], IsPlaneLimit β μ →
    ∀ (A : Finset (Site 0 0)) (F G : Config A n → ℂ), Measurable F → Measurable G →
    (∃ M : ℝ, ∀ r, ‖F r‖ + ‖G r‖ ≤ M) →
    ∀ (f g : FunL2 μ), (f =ᵐ[μ] F ∘ A.restrict) → (g =ᵐ[μ] G ∘ A.restrict) →
    ∀ (fR gR : ∀ R : ℕ, FunL2 (torusLaw β (R + 3) (R + 3) n)),
    (∀ R, fR R =ᵐ[torusLaw β (R + 3) (R + 3) n] fun q =>
      F (fun x => q (toTorus (R + 3) x))) →
    (∀ R, gR R =ᵐ[torusLaw β (R + 3) (R + 3) n] fun q =>
      G (fun x => q (toTorus (R + 3) x))) →
    ∀ T : ℝ, 0 ≤ T → ∀ δ : ℝ, 0 < δ → ∀ᶠ R : ℕ in atTop,
      ∀ τ ∈ Set.Icc 0 T,
        ‖⟪gR R, heat (torusLaw β (R + 3) (R + 3) n) τ (fR R)⟫_ℂ -
          ⟪g, heat μ τ f⟫_ℂ‖ ≤ δ

/-- u.s1719.corr-limit, application to L7800–L7848. Use `PointLocalHeatLimit.Stmt`
with the two spin observables on their union of sites. The components are bounded
and measurable by `memLp_harmonic`. -/
def PointCorrelationLimit.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (β : ℝ), 0 < β →
    ∀ (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ], IsPlaneLimit β μ →
    ∀ (l : ℕ) (x y : Site 0 0) (τ : ℝ), 0 ≤ τ →
      Tendsto (fun R : ℕ => corrHarmonic (torusLaw β (R + 3) (R + 3) n) l τ
        (toTorus (R + 3) x) (toTorus (R + 3) y)) atTop (𝓝 (corrHarmonic μ l τ x y))

end SigmaModel
