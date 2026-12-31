module

public import KPZ.Defs.SHF.Stationary

/-!
# Statements: units, scaling, and the limit points of the kernels (SHF paper, Section 2)

Source: `paper-shf/sections/02-setting.tex:47-101` (Lemma 2.1 `l.units`, Lemma 2.2 `l.scaling`,
(e.reduce)), `02-setting.tex:65-76` ((T1)-(T4)).

The properties (T2)-(T4) of Tsai's flow are replaced, for limit points, by statements proved
from the mollified equation:
* `RefLimitExists.Stmt` — every sequence `v_k → 0` has a subsequence along which the kernels
  converge in law at all real times (the uniform time modulus of Theorem 3.1 and
  `Foundations.FiniteListLimits`); replaces (T2).
* `SeqLimit.Stmt` — limits along sequences of `𝒮(θ)` are θ-limit points.
* `Units.partMass.Stmt`, `Units.partFlow.Stmt` — Lemma 2.1, for every side `l` (the plane is
  `l = ⊤`).
* `Scaling.partKernel.Stmt`, `Scaling.partLimit.Stmt` — Lemma 2.2: pathwise for dilations, and
  the class of θ-limit points is carried to the class of `(θ - 2 log R)`-limit points; the law
  identity (e.reduce) is then the definition of θ-limit points. Replaces (T3).
* `LimitMean.Stmt` — (T4), first half: the mean of `Z_{s,t}(dx,dy)` is `p_{t-s}(y-x) dx dy`
  (Fatou and uniform integrability).
* `LimitIndependence.Stmt`, `LimitInvariance.Stmt`, `LimitContinuity.Stmt` — independence over
  disjoint intervals of time, invariance under translations and the reversal of time (the
  properties of the kernels stated at `02-setting.tex:25,30`), continuity in probability in the
  times.

Departure from print: the paper uses these properties of SHF(θ) through (T1)-(T4); here each is a
statement about every limit point, which the library proves.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal CompactlySupported

namespace KPZ.SHF

/-- **Lemma 2.1 (Change of the unit of length), the masses.** For `R > 0` the family
`e^{G^{R²I}_{R²s,R²t}(Rx,Ry)}` for `(ε, v)` on the torus of side `l` has the finite-dimensional
law of the family `e^{G^I_{s,t}(x,y)}` for `(ε/R, v)` on the torus of side `l/R`, indexed by the
active sets `I`, times `s < t` and ends `x, y` (`02-setting.tex:47-53`). The kernels are these
masses times `p_{t-s}(y-x)`, and `R² p_{R²(t-s)}(R(y-x)) = p_{t-s}(y-x)`. -/
def Units.partMass.Stmt : Prop :=
  ∀ (η : Mollifier) (ε v R : ℝ), 0 < ε → 0 < v → 0 < R → ∀ l : ℝ≥0∞,
  ∀ (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (P₁ : Measure Ω₁)
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (ξ₁ : NoiseSpace l → Ω₁ → ℝ) (ξ₂ : NoiseSpace (l / ENNReal.ofReal R) → Ω₂ → ℝ),
    IsRegularWhiteNoise l ξ₁ P₁ → IsRegularWhiteNoise (l / ENNReal.ofReal R) ξ₂ P₂ →
    SameFddLaw P₁
      (fun q : {I : Set ℝ // IsActiveSet I} × ℝ × ℝ × Plane × Plane =>
        mass η ε v ξ₁ ((fun u => R ^ 2 * u) '' q.1.1) (R ^ 2 * q.2.1) (R ^ 2 * q.2.2.1)
          (Kernel.const Ω₁ (Measure.dirac (R • q.2.2.2.1, R • q.2.2.2.2))))
      P₂
      (fun q : {I : Set ℝ // IsActiveSet I} × ℝ × ℝ × Plane × Plane =>
        mass η (ε / R) v ξ₂ q.1.1 q.2.1 q.2.2.1
          (Kernel.const Ω₂ (Measure.dirac (q.2.2.2.1, q.2.2.2.2))))

/-- **Lemma 2.1, the flows.** The flow of the equation with `(ε, v)` on the torus of side `l`
has the finite-dimensional law of `dilate R` of the flow with `(ε/R, v)` on the torus of side
`l/R` (`02-setting.tex:47-53`, read on the measures `𝒵_{s,t}(x,y) dx dy`). -/
def Units.partFlow.Stmt : Prop :=
  ∀ (η : Mollifier) (ε v R : ℝ), 0 < ε → 0 < v → 0 < R → ∀ l : ℝ≥0∞,
  ∀ (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (P₁ : Measure Ω₁)
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (ξ₁ : NoiseSpace l → Ω₁ → ℝ) (ξ₂ : NoiseSpace (l / ENNReal.ofReal R) → Ω₂ → ℝ),
    IsRegularWhiteNoise l ξ₁ P₁ → IsRegularWhiteNoise (l / ENNReal.ofReal R) ξ₂ P₂ →
    SameFddLaw P₁ (flowPairings (kernelFlow η ε v ξ₁))
      P₂ (flowPairings (dilate R (kernelFlow η (ε / R) v ξ₂)))

/-- **Lemma 2.2 (Scaling), pathwise.** For every flow `Z` and `R > 0`,
`K^{Z,b}_{s,t}(x,y) = R² K^{dilate R Z, R²b}_{R²s,R²t}(Rx,Ry)` and the gains agree
(`02-setting.tex:82-92`). With `Z` a `(θ + 2 log R)`-limit point, `dilate R Z` is a θ-limit point
(`Scaling.partLimit.Stmt`), which is the printed law identity. -/
def Scaling.partKernel.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (Z : Flow Ω) (R b s t : ℝ) (x y : Plane) (ω : Ω),
    0 < R → 0 < b →
    flowKernel Z b s t x y ω =
      ENNReal.ofReal (R ^ 2) *
        flowKernel (dilate R Z) (R ^ 2 * b) (R ^ 2 * s) (R ^ 2 * t) (R • x) (R • y) ω ∧
    flowGain Z b s t x y ω =
      flowGain (dilate R Z) (R ^ 2 * b) (R ^ 2 * s) (R ^ 2 * t) (R • x) (R • y) ω

/-- **Lemma 2.2, the classes.** For `R > 0`, `Z` is a `(θ + 2 log R)`-limit point if and only if
`dilate R Z` is a θ-limit point; `dilate` composes multiplicatively (`02-setting.tex:82-92`,
(e.reduce)). -/
def Scaling.partLimit.Stmt : Prop :=
  ∀ (η : Mollifier) (θ R : ℝ), 0 < R →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω),
    (IsLimitPoint η (θ + 2 * Real.log R) P Z ↔ IsLimitPoint η θ P (dilate R Z)) ∧
    ∀ a, 0 < a → dilate a (dilate R Z) = dilate (a * R) Z

/-- **Existence of limit points at all real times** (replacing (T2)). For every
sequence of strengths `v_k → 0` and plane noises, a subsequence of the kernels in units of `R_*`
converges in law, at all real times, to a random flow. -/
def RefLimitExists.Stmt : Prop :=
  ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
  ∀ N : NoiseSequence, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Flow Ω), IsRandomFlow Z ∧
      FlowTendsto (fun k => N.P (φ k))
        (fun k => kernelFlow η (refCutoff (v (φ k))) (v (φ k)) (N.ξ (φ k))) P Z

/-- **Limits along `𝒮(θ)` are θ-limit points**. If `(ε_k, v_k) ∈ 𝒮(θ)` and the plane
kernels with these parameters converge in law to a random flow `Z`, then `Z` is a θ-limit
point. With `RefLimitExists.Stmt` and Lemma 2.1, every sequence of `𝒮(θ)` has such limits. -/
def SeqLimit.Stmt : Prop :=
  ∀ (η : Mollifier) (θ : ℝ) (ε v : ℕ → ℝ), IsCriticalSequence η θ ε v →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω),
    IsRandomFlow Z → IsLimitAlong η ε v P Z → IsLimitPoint η θ P Z

/-- **The mean of a limit point** ((T4), first half, `02-setting.tex:74`): for `s < t` and
measurable `f ≥ 0`, `E[Z_{s,t}(f)] = ∬ f(x,y) p_{t-s}(y-x) dx dy`. -/
def LimitMean.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsRefLimitPoint η P Z →
  ∀ (s t : ℝ), s < t → ∀ f : Plane × Plane → ℝ≥0∞, Measurable f →
    ∫⁻ ω, ∫⁻ z, f z ∂(Z s t ω) ∂P =
      ∫⁻ z, f z * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1))

/-- **Independence over disjoint intervals of time** (for limit points; not stated separately in
the paper, used as (a5), `04-stationary.tex:49`, and in the proofs of Sections 4 and 6):
the pairings at the tests in `(-∞, u]` are independent of those in `[u, ∞)`. -/
def LimitIndependence.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsRefLimitPoint η P Z → ∀ u : ℝ,
    Indep (flowSigma Z {q | q.1.2.1 ≤ u}) (flowSigma Z {q | u ≤ q.1.1}) P

/-- **Invariance** ((T3), `02-setting.tex:69-73`, and `02-setting.tex:32`, for limit points): the
law of a limit point is invariant
under translations in time and space and under the reversal of time. -/
def LimitInvariance.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsRefLimitPoint η P Z →
    (∀ (τ : ℝ) (e : Plane), SameFddLaw P (flowPairings (translate τ e Z)) P (flowPairings Z)) ∧
    SameFddLaw P (flowPairings (reverse Z)) P (flowPairings Z)

/-- **Continuity in probability in the times**: for a test `f`, `Z_{s',t'}(f)` tends
to `Z_{s,t}(f)` in probability as `(s',t') → (s,t)`, `s < t`. -/
def LimitContinuity.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsRefLimitPoint η P Z →
  ∀ (s t : ℝ), s < t → ∀ f : C_c(Plane × Plane, ℝ),
    TendstoInMeasure P (fun (st : ℝ × ℝ) ω => pairing Z st.1 st.2 f ω) (𝓝 (s, t))
      (pairing Z s t f)

end KPZ.SHF
