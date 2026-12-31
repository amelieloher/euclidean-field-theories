module

public import KPZ.Defs.Strong.Units
public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Paper 2, Corollary 7.3: all ends at once, on the plane; and its `L¹` step

Source: `paper-strong/sections/07-measurements.tex:189–204` (`c.box.plane`), with the coupling of
the noises of `07-measurements.tex:79` ((e.strong.coupled) and the paragraph before it).

The proof of Corollary 7.3 has a step that the SHF paper cites on its own ("By the proof of
[ALstrong, Corollary 7.3] ... the gain of the torus converges in probability to that of the
plane", SHF `07-polymer.tex:92`, `:144`): under the coupling, the torus kernel converges to the
plane kernel in `L¹` for each pair of ends, and so the gains converge in probability. It is
stated here as `TorusPlaneL1.Stmt` (the kernels, any active set) and `TorusPlaneGain.Stmt` (the
two-ended gains).

The coupling is the hypothesis that the masses restricted to the paths that stay in the disk
`|x| ≤ l/4` during the active times agree almost surely; `Foundations.CellCoupling` provides, for
every side `l`, a probability space with such a pair of regular white noises.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Strong

/-- **The `L¹` step of the proof of Corollary 7.3** (torus kernel → plane kernel).

`paper-strong/sections/07-measurements.tex:197–200`: "Fix ends `x, y ∈ ℝ²`. A bridge from `x`
to `y` that stays in the disk `|z| ≤ L/4` collects the same noise in both, so the two kernels
differ only by the parts from the bridges that leave this disk. Each weight has mean one, so each
of these parts has mean `p_t(y-x) P^{x,y}_{0,t}[sup_r |X_r| > L/4]`, and
`E[|K^{(L)}_{0,t}(x,y) - K_{0,t}(x,y)|] ≤ 2 p_t(y-x) P^{x,y}_{0,t}[sup_r |X_r| > L/4] → 0`
`(L → ∞)`."

Lean form: for every active set `I` (finite union of bounded intervals) and every `s < t`, the
masses `M = K/p_{t-s}(y-x)` (`mass … (δ_{(x,y)})`, normalised by the bridge) of a torus noise and
a plane noise on one probability space whose restricted masses on the disk of radius `l/4` agree
almost surely satisfy `E|M^{(l)} - M| ≤ 2 P^{x,y}_{s,t}[X leaves the disk during I ∩ [s,t]]`
(first conjunct), and that exit probability tends to `0` as the radius grows (second conjunct:
for every `ε > 0` it is `≤ ε` for all radii `R ≥ R₀`). The paper's interval is `[0,t]` with the
noise on `[1,t-1]`; "which applies to every interval of time" (SHF `07-polymer.tex:144`). -/
def TorusPlaneL1.Stmt : Prop :=
  (∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξl : NoiseSpace l → Ω → ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ),
      IsRegularWhiteNoise l ξl P → IsRegularWhiteNoise ⊤ ξ P →
    ∀ (s t : ℝ), s < t → ∀ I : Set ℝ, IsActiveSet I → ∀ x y : Plane,
      let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (x, y))
      let B := Metric.closedBall (0 : Plane) (l.toReal / 4)
      restrictedMass η d v ξl I s t ν B =ᵐ[P] restrictedMass η d v ξ I s t ν B →
      ∫⁻ ω, ENNReal.ofReal |(mass η d v ξl I s t ν ω).toReal - (mass η d v ξ I s t ν ω).toReal| ∂P
        ≤ 2 * bridge s t x y {X | ∃ r ∈ I ∩ Set.Icc s t, X r ∉ B}) ∧
  ∀ (s t : ℝ) (x y : Plane) (ε : ℝ), 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
    bridge s t x y {X | ∃ r ∈ Set.Icc s t, X r ∉ Metric.closedBall (0 : Plane) R} ≤
      ENNReal.ofReal ε

/-- **The gains of the torus converge in probability to those of the plane** (the step "Since
`K_{0,t}(x,y) > 0`, `G^{(L)}_{0,t}(x,y) → G_{0,t}(x,y)` in probability" of the proof of
Corollary 7.3, `paper-strong/sections/07-measurements.tex:200`).

Lean form: for fixed `η, d, v`, times `s + 2 ≤ t` and ends `x, y`, and every `ε > 0`, there is
`L₀` such that for every finite side `l ≥ L₀` and every coupled pair of regular white noises
(torus and plane, on one probability space, whose restricted masses on the disk of radius `l/4`
agree almost surely for the active set `[s+1, t-1]`), the two-ended gains satisfy
`P[|G^{(l)}_{s,t}(x,y) - G_{s,t}(x,y)| ≥ ε] ≤ ε`. `L₀` does not depend on the coupling. -/
def TorusPlaneGain.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ), 0 < d → 0 ≤ v →
  ∀ (s t : ℝ), s + 2 ≤ t → ∀ x y : Plane, ∀ ε : ℝ, 0 < ε →
  ∃ L₀ : ℝ, ∀ l : ℝ≥0∞, ENNReal.ofReal L₀ ≤ l → l < ⊤ → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξl : NoiseSpace l → Ω → ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ),
      IsRegularWhiteNoise l ξl P → IsRegularWhiteNoise ⊤ ξ P →
      (let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (x, y))
        let B := Metric.closedBall (0 : Plane) (l.toReal / 4)
        restrictedMass η d v ξl (Set.Icc (s + 1) (t - 1)) s t ν B =ᵐ[P]
          restrictedMass η d v ξ (Set.Icc (s + 1) (t - 1)) s t ν B) →
      P {ω | ε ≤ |twoEndedHeight η d v ξl s t x y ω - twoEndedHeight η d v ξ s t x y ω|} ≤
        ENNReal.ofReal ε

/-- **Corollary 7.3 of paper 2, window form.** The bound of Lemma 7.2 (`PeriodicBoxBounds.Stmt`,
`Statements/Sec10/Boxes.lean`) holds on the plane: for every `Cw ≥ 1`, `α > 0`, `1 ≤ p < ∞` there
is `C` such that for every white noise on the plane, every `(d, v) ∈ 𝔉_±(Cw)`, every `s`
and every `t ≥ 2`,
`‖sup_{x,y} |G_{s,s+t}(𝓇(t)x, 𝓇(t)y) - γt| / (1+|x|+|y|)^α‖_p ≤ C A(t)`.

The supremum is taken in `ℝ≥0∞`, as in `PeriodicBoxBounds.Stmt`; the conclusion says that it is in
`L^p` with the bound. The proof (`boxPlaneWindow`) gives `3 C(p, α)`, with `C(p, α)` the constant
of `PeriodicBoxBounds.Stmt` for the same `Cw`; since the constant of Lemma 7.2 may be enlarged,
this is the paper's "with the constant `C(p,α)` of Lemma 7.2". -/
def BoxPlaneWindow.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
  ∀ (α p : ℝ), 0 < α → 1 ≤ p → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
  ∀ (d v : ℝ), TwoSidedWindow Cw d v →
  ∀ (s t : ℝ), 2 ≤ t →
    let r := growthRadius η d v P ξ t
    let X := fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
      (|twoEndedHeight η d v ξ s (s + t) (r • x) (r • y) ω - velocity η d v P ξ * t| /
        (1 + ‖x‖ + ‖y‖) ^ α)
    MemLp X (ENNReal.ofReal p) P ∧
      eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * twoEndedGrowthSize η d v P ξ t)

/-- **Corollary 7.3 of paper 2** (All ends at once, on the plane).

`paper-strong/sections/07-measurements.tex:189–194`: "For `t ≥ 2`, `α > 0` and `1 ≤ p < ∞`
`‖sup_{x,y ∈ ℝ²} |G_{0,t}(𝓇(t)x, 𝓇(t)y) - γt| / (1+|x|+|y|)^α‖_p ≤ C(p,α) A(t)`, with the
constant `C(p,α)` of Lemma 7.2."

Lean form: units of `R_*` (cutoff `e^{-2π/v}`), `0 < v ≤ V`, on the plane; `C` depends on `η`,
`V`, `α`, `p` only (three times the constant of `PeriodicBoxBounds.Stmt` for `Cw = max V 1`, see
`BoxPlaneWindow.Stmt`); the noise is an arbitrary white noise on an arbitrary probability space;
`A = size`, `𝓇(t) = √(t A(t))` (`growthRadius`), `γ = velocity`. The supremum is in `ℝ≥0∞` and
the conclusion includes that it lies in `L^p`. -/
def BoxPlane.Stmt : Prop :=
  ∀ (η : Mollifier) (V : ℝ), 0 < V →
  ∀ (α p : ℝ), 0 < α → 1 ≤ p → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
  ∀ v : ℝ, 0 < v → v ≤ V → ∀ t : ℝ, 2 ≤ t →
    let r := growthRadius η (starCutoff v) v P ξ t
    let X := fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
      (|twoEndedHeight η (starCutoff v) v ξ 0 t (r • x) (r • y) ω -
          velocity η (starCutoff v) v P ξ * t| / (1 + ‖x‖ + ‖y‖) ^ α)
    MemLp X (ENNReal.ofReal p) P ∧
      eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * size η v P ξ t)

end KPZ.Strong
