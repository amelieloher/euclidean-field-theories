module

public import Phi44Eps.Defs.P1b.CriticalDynamicsDefs
public import Phi44Eps.Defs.P1b.FiniteDiffusion

/-!
# Background for the Langevin dynamics (paper, lines 357, 363, 5661–5680)

What the definitions of `Phi44Eps.Defs.P1b.Langevin` and `Phi44Eps.Defs.P1b.FiniteDiffusion` need in order to mean the paper's objects. The
existence and uniqueness of the critical dynamics itself is Theorem F and Proposition 15.6, not background.

* `NoiseWithInitialField.Stmt`: the setting of Theorem F exists. (Kolmogorov extension with continuous paths, and products.)
* `InteractionClassAtOrigin.Stmt`: the class of Theorem F (sums at the site `0`) is the class of `IsLangevinPath` (sums at every site).
* `FiniteLangevinPathExistsUnique.Stmt`, `FiniteLangevinReversible.Stmt`: the finite system of line 5673.
* `DiffusionSemigroupProperties.Stmt`: the literal limit `diffusionSemigroup` exists and is the semigroup of the closed form.
* `FiniteLangevinSemigroup.Stmt`: it is the semigroup of the dynamics (line 5673, "its generator `𝓛 = −∂*∂` is the self-adjoint closure of …").
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Phi44Eps

/-- Background (line 357): for every law `μ` of a field on a countable set there are, on one probability space, a white noise and a
field with the law `μ` which is independent of it. -/
def NoiseWithInitialField.Stmt : Prop :=
  ∀ (X : Type) [Countable X] (μ : Measure (X → ℝ)) [IsProbabilityMeasure μ],
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : X → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → X → ℝ),
      IsProbabilityMeasure P ∧ IsNoiseWithInitialField μ W φ₀ P

/-- Background (lines 364, 5664–5671): for a path that is continuous at every site, the condition of Theorem F, that the sums
`∑_y |A(0,y) u(t,y)|` are integrable in `t` on bounded intervals, implies the same for `∑_y |A(x,y) u(t,y)|` at every site `x`. Reason: by
(e.ferro.kernels) `|A(x,y)| ≤ C_x |A(0,y)|` for all `y`. -/
def InteractionClassAtOrigin.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ u : ℝ≥0 → Field, (∀ x, Continuous fun t => u t x) →
    (∀ T : ℝ≥0, ∫⁻ s in Set.Icc (0 : ℝ) T, ∑' y, ‖latticeInteraction ε 0 y * u s.toNNReal y‖ₑ < ⊤) →
      ∀ (x : Site) (T : ℝ≥0), ∫⁻ s in Set.Icc (0 : ℝ) T, ∑' y, ‖latticeInteraction ε x y * u s.toNNReal y‖ₑ < ⊤

/-- Background (line 5673): "This is a finite system […]. Since the cubic term is monotone, there is exactly one solution for every initial
field." For every matrix `A`, every mass `m`, every coupling `g ≥ 0` and every continuous path `w` of the noise with `w(0) = 0`. -/
def FiniteLangevinPathExistsUnique.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (A : X → X → ℝ) (m g : ℝ), 0 ≤ g →
    ∀ w : X → ℝ≥0 → ℝ, (∀ x, Continuous (w x)) → (∀ x, w x 0 = 0) →
      ∀ u₀ : X → ℝ, ∃! u : ℝ≥0 → X → ℝ, u 0 = u₀ ∧ IsLangevinPath A m g w u

/-- Background (line 5673): the dynamics of a finite system with a symmetric interaction `A`, a mass `m` and a coupling `0 < g < ∞` "is stationary
and reversible if the initial field has the density proportional to `e^{-H}`", `H(φ) = ½⟨φ,Aφ⟩ + ∑ₓ (m/2 φ(x)² + g/4 φ(x)⁴)`; and its paths have
exactly one law. -/
def FiniteLangevinReversible.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (A : Matrix X X ℝ) (m : ℝ) (g : ℝ≥0∞), A.IsSymm → 0 < g → g < ⊤ →
    let μ := ferroLaw g 0 (-(A + Matrix.diagonal fun _ => m)) 0
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : X → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → X → ℝ),
      IsLangevinFrom A m g.toReal μ W φ P → IsStationaryProcess φ P ∧ IsReversibleProcess φ P) ∧
    ∃! Q : Measure C(ℝ≥0, X → ℝ), IsLangevinPathLaw A m g.toReal μ id Q

/-- Background (lines 5673, 5814, 5820, 5831, 6126–6177): for a probability measure `μ = e^{-U}` on `ℝ^X` with a function `U` of class `C²`, and an
invertible matrix `B`:
the gradient is closable; the infimum `diffusionResponse` is `⟨f, f − κ(κ − 𝓛)⁻¹f⟩`; the limit in `diffusionSemigroup` exists; and it is a strongly
continuous semigroup of symmetric contractions of `L²(μ)` with `κ(κ − 𝓛)⁻¹ = ∫₀^∞ κe^{-κt} e^{t𝓛} dt`. -/
def DiffusionSemigroupProperties.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → ContDiff ℝ 2 U →
    ∀ μ : Measure (X → ℝ), μ = volume.withDensity (fun φ => ENNReal.ofReal (Real.exp (-U φ))) → IsProbabilityMeasure μ →
      (∀ V, InFormDomain μ 0 V → V = 0) ∧
      ∀ f : Lp ℝ 2 μ,
        (∀ κ : ℝ, 0 < κ → diffusionResponse B μ κ f = ⟪f, f - diffusionResolvent B μ κ f⟫_ℝ) ∧
        (∀ t : ℝ, 0 < t → Tendsto (fun k : ℕ => (diffusionResolvent B μ (k / t))^[k] f) atTop (𝓝 (diffusionSemigroup B μ t f))) ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → diffusionSemigroup B μ (s + t) f = diffusionSemigroup B μ s (diffusionSemigroup B μ t f)) ∧
        (∀ (t : ℝ) (h : Lp ℝ 2 μ), 0 ≤ t → ⟪h, diffusionSemigroup B μ t f⟫_ℝ = ⟪diffusionSemigroup B μ t h, f⟫_ℝ) ∧
        (∀ t : ℝ, 0 ≤ t → ‖diffusionSemigroup B μ t f‖ ≤ ‖f‖) ∧
        ContinuousOn (fun t => diffusionSemigroup B μ t f) (Set.Ici 0) ∧
        ∀ κ : ℝ, 0 < κ → diffusionResolvent B μ κ f =
          ∫ t in Set.Ioi (0 : ℝ), (κ * Real.exp (-κ * t)) • diffusionSemigroup B μ t f

/-- Background (line 5673): the semigroup of the closed form `𝔼[|∂F|²]` is that of the dynamics. For the finite system of
`FiniteLangevinReversible.Stmt`, started from its law `μ`, and `f, h ∈ L²(μ)`: `𝔼[h(φ(0)) f(φ(t))] = ⟨h, e^{t𝓛}f⟩`. -/
def FiniteLangevinSemigroup.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (A : Matrix X X ℝ) (m : ℝ) (g : ℝ≥0∞), A.IsSymm → 0 < g → g < ⊤ →
    let μ := ferroLaw g 0 (-(A + Matrix.diagonal fun _ => m)) 0
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : X → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → X → ℝ),
      IsLangevinFrom A m g.toReal μ W φ P → ∀ (f h : Lp ℝ 2 μ) (t : ℝ≥0),
        Integrable (fun ω => h (φ 0 ω) * f (φ t ω)) P ∧
        observableCorr φ P h f t = ⟪h, diffusionSemigroup 1 μ t f⟫_ℝ

end Phi44Eps
