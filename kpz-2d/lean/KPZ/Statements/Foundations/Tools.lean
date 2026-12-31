module

public import KPZ.Defs.Heights
public import KPZ.Statements.Transform
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# General tools: the space of heights, Kolmogorov–Chentsov, the maximum principle, isometries of
the torus

Background used without comment in Steps 1 and 3 of the proof of Proposition 5.1 (tightness and
laws on `C(𝕋_l)`, comparison, symmetries), in Step 2 of the proof of Theorem 11.1 (Kolmogorov's
criterion) and in Proposition 5.1 ("invariant under translations and reflections").

The declarations are `HeightBasics`, `KolmogorovChentsov`, `MaximumPrinciple` and `TorusIsometry`.
None is a statement of the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Laplacian

namespace KPZ.Foundations

/-- **The space of heights.** For `0 < l < ∞`: the spatial average and the centring are
continuous on `C(ℝ², ℝ)`; the oscillation and the set of `l`-periodic heights are measurable; a
periodic height is bounded and satisfies `|h(x) - ⟨h⟩| ≤ osc h`; and two finite measures on
heights with the same finite-dimensional laws (images under `h ↦ (h(x_1), …, h(x_k))`) are equal.

Not in the paper. Used for laws of heights and the transfer of the stationary law between
probability spaces (`StationaryLaw`), in `StationaryMoments`, and in `FlowSmoothing`
(`‖center h‖_∞ ≤ osc h`, used at Step 2 of the proof of Lemma 7.1: "`‖φ_t‖_∞ ≤ osc H_t`"). -/
def HeightBasics.Stmt : Prop :=
  ∀ l : ℝ≥0∞, 0 < l → l < ⊤ →
    Continuous (fun h : Height => cellMean l h) ∧ Continuous (center l) ∧
    Measurable (fun h : Height => osc h) ∧ MeasurableSet {h : Height | IsPeriodic l h} ∧
    (∀ h : Height, IsPeriodic l h → (∃ C : ℝ, ∀ x, |h x| ≤ C) ∧ ∀ x, |center l h x| ≤ osc h) ∧
    ∀ μ ν : Measure Height, IsFiniteMeasure μ → IsFiniteMeasure ν →
      (∀ (k : ℕ) (x : Fin k → Plane),
        μ.map (fun h : Height => fun i => h (x i)) = ν.map (fun h : Height => fun i => h (x i))) →
      μ = ν

/-- **Kolmogorov–Chentsov on the cube `[0,1]^k`, values in a complete separable metric space.**
If `E[d(X_s, X_t)^p] ≤ M ‖s - t‖^{k+q}` on the cube, with `p, q > 0`, then `X` has a
modification on the cube that is continuous for every sample point.

Step 2 of the proof of Theorem 11.1 ("continuity in time ... by Kolmogorov's criterion", two time
parameters). Here it is used only for the version of the noise continuous in time in
`FlowSolves`, with `k = 1`. -/
def KolmogorovChentsov.Stmt : Prop :=
  ∀ (k : ℕ) (E : Type) [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : (Fin k → ℝ) → Ω → E), (∀ t, Measurable (X t)) →
  ∀ p q M : ℝ, 0 < p → 0 < q → 0 ≤ M →
    (∀ s ∈ Set.Icc (0 : Fin k → ℝ) 1, ∀ t ∈ Set.Icc (0 : Fin k → ℝ) 1,
      ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ ENNReal.ofReal (M * dist s t ^ ((k : ℝ) + q))) →
    ∃ Y : (Fin k → ℝ) → Ω → E, (∀ t, Measurable (Y t)) ∧
      (∀ t ∈ Set.Icc (0 : Fin k → ℝ) 1, Y t =ᵐ[P] X t) ∧
      ∀ ω, ContinuousOn (fun t => Y t ω) (Set.Icc (0 : Fin k → ℝ) 1)

/-- **The weak maximum principle on the torus.** Let `0 < l < ∞` and `a ≤ b`. Let `δ` be
continuous on `[a, b] × ℝ²`, `l`-periodic in space, `C²` in space on `(a, b)`, with
`∂_t δ = ½Δδ + B·∇δ` on `(a, b) × ℝ²` for some vector field `B`. Then `sup |δ_t| ≤ sup |δ_a|` for
`t ∈ [a, b]`.

Step 1 of the proof of Proposition 5.1 ("comparison on `[0,t]` ... contraction of heights in
supremum norm"); Step 3 of the same proof (the difference of two solutions solves
`∂_t δ = ½Δδ + ½∇(H+H')·∇δ`). Not needed for the flow defined by (8.4) (`FlowBasic` gives the
comparison); used for uniqueness in `FlowSolves`. No bound on `B` is needed: at a spatial extremum
`∇δ = 0`. -/
def MaximumPrinciple.Stmt : Prop :=
  ∀ l : ℝ≥0∞, 0 < l → l < ⊤ → ∀ a b : ℝ, a ≤ b →
  ∀ (δ : ℝ → Plane → ℝ) (B : ℝ → Plane → Plane),
    ContinuousOn (fun p : ℝ × Plane => δ p.1 p.2) (Set.Icc a b ×ˢ Set.univ) →
    (∀ t ∈ Set.Icc a b, IsPeriodic l (δ t)) →
    (∀ t ∈ Set.Ioo a b, ContDiff ℝ 2 (δ t)) →
    (∀ t ∈ Set.Ioo a b, ∀ x,
      HasDerivAt (fun r => δ r x) (Δ (δ t) x / 2 + fderiv ℝ (δ t) x (B t x)) t) →
  ∀ M : ℝ, (∀ x, |δ a x| ≤ M) → ∀ t ∈ Set.Icc a b, ∀ x, |δ t x| ≤ M

/-- **Isometries of the torus carry the noise and the kernels.** Let `0 < d ≤ l < ∞`,
`0 ≤ v`, and `e` an affine isometry of the plane whose linear part preserves `lℤ²`. The map
`S(r, z) = (r, e(z) mod l)` preserves the measure of `ℝ × 𝕋_l` (so `mapNoise S 1 ξ` is a regular
white noise when `ξ` is, by `MapNoise`), and for every jointly measurable noise process `ξ`, at
every sample point, `Π^I_{s,t}(e x, e y)` for `mapNoise S 1 ξ` equals `Π^I_{s,t}(x, y)` for `ξ`.

Step 3 of the proof of Proposition 5.1: "translations and reflections by symmetry of the equation
and noise". `η` is radial, so `η^l_d(e x - e z) = η^l_d(x - z)`; the standard bridge is isotropic.
This completes `SpaceTimeMaps` and `MassTransform` (translations, time shifts, reversal, units) by
rotations and reflections. Used in `StationaryInvariance`. -/
def TorusIsometry.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ e : Plane ≃ᵃⁱ[ℝ] Plane, (∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) →
    let S : ℝ × Plane → ℝ × Plane := fun p => (p.1, torusRep l (e p.2))
    Measurable S ∧ (spaceTimeMeasure l).map S = spaceTimeMeasure l ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ),
      Measurable (Function.uncurry ξ) →
    ∀ (I : Set ℝ), MeasurableSet I → Bornology.IsBounded I → ∀ (s t : ℝ), s < t →
    ∀ (x y : Plane) (ω : Ω),
      transitionKernel η d v (mapNoise (l' := l) S 1 ξ) I s t (e x) (e y) ω =
        transitionKernel η d v ξ I s t x y ω

end KPZ.Foundations
