module

public import KPZ.Defs.SHF.LimitPoint
public import KPZ.Defs.SHF.Landscape

/-!
# Statements: convergence of the smoothed kernels (SHF paper, Lemma 2.3)

Source: `paper-shf/sections/02-setting.tex:144-156` (Lemma 2.3 `l.limit`), proof at
`02-setting.tex:158-174`.

Conventions. The equation is the plane equation in units of `R_*`: smoothing length
`refCutoff v = e^{-2π/v}`, strength `v`;
`G^b_{s,t}(x,y) = smoothedGain η (refCutoff v) v ξ b s t x y`.
"As `v → 0`" is read along a sequence `v_k → 0` along which the plane kernels `𝒵^{(k)}` of a
noise sequence `N` converge in law to a reference limit point `Z` (`FlowTendsto`), and the limit
objects are those of `Z`: `K^{Z,b}`, `G^{Z,b}` (`flowKernel`, `flowGain`).

Parts:
* `KernelLimit.partBounds.Stmt` — (a), for the mollified equation (no limit is involved).
* `KernelLimit.partTests.Stmt` — (b): convergence in law of `∬ f_j 𝒵_{s_j,t_j}` for measurable
  `f_j ≥ 0` with `∬ f_j p_{t_j-s_j} < ∞`.
* `KernelLimit.partFunctions.Stmt` — (c): positivity, finiteness and convexity of `K^{Z,b}`, and
  convergence in law of the gains as functions (`KernelSlice`, locally uniform), jointly for
  finitely many `(b,s,t)` and jointly with the variables of (b).
* `KernelLimit.partMoments.Stmt` — (d): convergence of `E[Ψ(G)]` for continuous `Ψ` of
  polynomial growth, the bounds of (a) for `G^{Z,b}`, and `E[e^{G^{Z,b}}] = 1`.

Departures from print: the limit is a limit point, not SHF(θ_*); "constants
depending only on `V`, `ρ` and `max(b,1)`" is read as uniform over `b ≤ B` for each `B ≥ 1`;
`‖·‖_p` is `eLpNorm` with exponent `ofReal p`; in (c) "for all `x, y`" holds on one almost sure
event.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- The tests of Lemma 2.3(b): `s < t` and a measurable `f ≥ 0` with
`∬ f(x,y) p_{t-s}(y-x) dx dy < ∞`. -/
def IntegrableTest : Type :=
  {q : ℝ × ℝ × (Plane × Plane → ℝ≥0∞) // q.1 < q.2.1 ∧ Measurable q.2.2 ∧
    ∫⁻ z, q.2.2 z * ENNReal.ofReal (heatKernel (q.2.1 - q.1) (z.2 - z.1)) < ⊤}

/-- The value `Z_{s,t}(f)` of a flow at an `IntegrableTest`. -/
def integrableTestValue {Ω : Type*} (Z : Flow Ω) (q : IntegrableTest) (ω : Ω) : ℝ :=
  (∫⁻ z, q.1.2.2 z ∂(Z q.1.1 q.1.2.1 ω)).toReal

/-- The smoothing triples `(b, s, t)` with `b > 0` and `t - s > 2b`. -/
def SmoothingTriple : Type := {q : ℝ × ℝ × ℝ // 0 < q.1 ∧ q.2.1 + 2 * q.1 < q.2.2}

/-- **Lemma 2.3(a).** For `0 < v ≤ V`, `0 < b ≤ B`, `t - s ≥ 2b`, all `x, y`:
`-C (t-s)/b ≤ E[G^b_{s,t}(x,y)] ≤ 0` and `‖G - E G‖_p ≤ C(p) ((t-s)/b)^{1/2}`. -/
def KernelLimit.partBounds.Stmt : Prop :=
  ∀ (η : Mollifier) (V B : ℝ), 0 < V → 1 ≤ B →
  ∃ C : ℝ, 0 < C ∧ ∃ Cp : ℝ → ℝ, (∀ p, 0 < Cp p) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ v b s t : ℝ, 0 < v → v ≤ V → 0 < b → b ≤ B → s + 2 * b ≤ t → ∀ x y : Plane,
    let G := smoothedGain η (refCutoff v) v ξ b s t x y
    ∫ ω, G ω ∂P ≤ 0 ∧ -C * ((t - s) / b) ≤ ∫ ω, G ω ∂P ∧
    ∀ p : ℝ, 1 ≤ p →
      eLpNorm (fun ω => G ω - ∫ ω', G ω' ∂P) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Cp p * Real.sqrt ((t - s) / b))

/-- **Lemma 2.3(b).** Along a sequence `v_k → 0` along which the kernels converge to `Z`, the
integrals `∬ f_j 𝒵_{s_j,t_j}` of integrable tests converge in finite-dimensional law to
`Z_{s_j,t_j}(f_j)`. -/
def KernelLimit.partTests.Stmt : Prop :=
  ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
  ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsRandomFlow Z →
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z →
    FddTendsto N.P
      (fun k => integrableTestValue (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k))) P
      (integrableTestValue Z)

/-- **Lemma 2.3(c).** For a reference limit point `Z` and `t - s > 2b`: almost surely
`0 < K^{Z,b}_{s,t}(x,y) < ∞` for all `x, y`, and `log K^{Z,b}_{s,t}(x,y) + (|x|²+|y|²)/(2b)` is
convex. Along a sequence as in (b), the gains `G^b_{s_i,t_i}` converge in law to
`G^{Z,b_i}_{s_i,t_i}`
as functions (`KernelSlice`, compact-open topology), jointly for finitely many `(b_i, s_i, t_i)`
and jointly with finitely many variables of (b). -/
def KernelLimit.partFunctions.Stmt : Prop :=
  (∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsRefLimitPoint η P Z → ∀ q : SmoothingTriple,
    ∀ᵐ ω ∂P, (∀ x y : Plane, 0 < flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω ∧
        flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω < ⊤) ∧
      ConvexOn ℝ Set.univ (fun z : Plane × Plane =>
        Real.log (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω).toReal +
          (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * q.1.1))) ∧
  ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
  ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsRandomFlow Z →
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z →
  ∀ (n m : ℕ) (g : Fin n → SmoothingTriple) (j : Fin m → IntegrableTest),
    TendstoInDistribution
      (fun k ω => ((fun i => sliceOf fun z : Plane × Plane =>
          smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) (g i).1.1 (g i).1.2.1 (g i).1.2.2
            z.1 z.2 ω),
        fun i => integrableTestValue (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) (j i) ω))
      atTop
      (fun ω => ((fun i => sliceOf fun z : Plane × Plane =>
          flowGain Z (g i).1.1 (g i).1.2.1 (g i).1.2.2 z.1 z.2 ω),
        fun i => integrableTestValue Z (j i) ω))
      N.P P

/-- **Lemma 2.3(d).** Along a sequence as in (b), for `t - s > 2b`, all `x, y` and every
continuous `Ψ` with `|Ψ(g)| ≤ C₀(1 + |g|^n)`, `E[Ψ(G^b_{s,t}(x,y))] → E[Ψ(G^{Z,b}_{s,t}(x,y))]`;
the bounds of (a) hold for `G^{Z,b}_{s,t}(x,y)`, uniformly over reference limit points; and
`E[e^{G^{Z,b}_{s,t}(x,y)}] = 1`. -/
def KernelLimit.partMoments.Stmt : Prop :=
  (∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
    ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Z : Flow Ω), IsRandomFlow Z →
      FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z →
    ∀ q : SmoothingTriple, ∀ x y : Plane, ∀ (Ψ : ℝ → ℝ) (C₀ : ℝ) (n : ℕ), Continuous Ψ →
      (∀ g, |Ψ g| ≤ C₀ * (1 + |g| ^ n)) →
      Tendsto (fun k => ∫ ω, Ψ (smoothedGain η (refCutoff (v k)) (v k) (N.ξ k)
          q.1.1 q.1.2.1 q.1.2.2 x y ω) ∂N.P k) atTop
        (𝓝 (∫ ω, Ψ (flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y ω) ∂P))) ∧
  (∀ (η : Mollifier) (B : ℝ), 1 ≤ B →
    ∃ C : ℝ, 0 < C ∧ ∃ Cp : ℝ → ℝ, (∀ p, 0 < Cp p) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω),
      IsRefLimitPoint η P Z → ∀ q : SmoothingTriple, q.1.1 ≤ B → ∀ x y : Plane,
      let G := flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y
      let r := (q.1.2.2 - q.1.2.1) / q.1.1
      ∫ ω, G ω ∂P ≤ 0 ∧ -C * r ≤ ∫ ω, G ω ∂P ∧
      (∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => G ω - ∫ ω', G ω' ∂P) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Cp p * Real.sqrt r)) ∧
      ∫ ω, Real.exp (G ω) ∂P = 1)

end KPZ.SHF
