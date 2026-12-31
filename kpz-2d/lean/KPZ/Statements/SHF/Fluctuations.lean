module

public import KPZ.Statements.SHF.Transfer
public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Statements.Sec08.Removal
public import KPZ.Statements.Window

/-!
# Statements: removals, disks, and the fluctuations of the flow (SHF paper, Section 6, Theorem C)

Source: `paper-shf/sections/06-fluctuations.tex:11-17` (Lemma 6.1 `l.rem`),
`06-fluctuations.tex:86-92` (Lemma 6.2 `l.ball`), `01-introduction.tex:191-219` (Theorem C
`t.C`).

Conventions. A flow of parameter `θ` is a θ-limit point `Z`; `R_* = R_*(θ)`,
`A_θ(T) = flowSize P Z (R_*²) T`, `𝔯_θ(T) = flowRadius P Z (R_*²) T`,
`G_θ(T) = flowGain Z (R_*²) 0 T 0 0`, `γ₀ = gammaZero η θ P Z`.
Lemma 6.1 concerns the mollified equation on the plane, under (e.window.one) (`KPZ.Window V'`);
Lemma 6.2 the plane equation in units of `R_*`, with `D_T(q) = diskLog (kernelFlow …) T q`.

Departures from print:
* Constants come first and serve every limit point (the
  paper's constants depend on `ρ` only, so one constant serves every limit point).
* Theorem C(a), second sentence (`A_θ(1)` as a function of `θ`): stated for the dilations
  `dilate (R_*(θ)) Z₀` of one reference limit point `Z₀`; without (T1) the comparison of two
  parameters is meaningful only within one scaling class (the printed proof,
  `06-fluctuations.tex:27`, uses (T1) for it). Under `TsaiFacts θ` all
  θ-limit points have one law, and the printed form follows (not stated separately).
* `‖sup …‖_p ≤ …` is written with a dominating random variable `M`; "every interval `J`" is every
  closed interval `[a, b]`; the independent exponential is the second coordinate of `Ω × ℝ` under
  `P ⊗ Exp(1)`.
* Lemma 6.1: the law of ends is a probability measure `ω` on `ℝ² × ℝ²`; the active set `I` is any
  `KPZ.IsActiveSet`; `J = [a, b] ⊆ [s, t]`, `J₀ = middleHalf a b`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- The gain `G^I_{s,t}[ω] = log M^I_ω` of a deterministic law of ends `ω` ((e.G.omega)). -/
def gainOf (η : Mollifier) (d v : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (I : Set ℝ) (s t : ℝ) (μ : Measure (Plane × Plane)) (ω : Ω) : ℝ :=
  Real.log (mass η d v ξ I s t (Kernel.const Ω μ) ω).toReal

/-- **Lemma 6.1 (A removal changes the gain by at most a constant in `L^p`).** Under
(e.window.one) with `V' ≥ 1` on the plane: `‖G^I_{s,t}[ω] - G^{I∖J₀}_{s,t}[ω]‖_p ≤ C(p)` and
`E[Ξ^{-p}] ≤ C(p)` for `Ξ = exp(G^I - G^{I∖J₀})`; consequently, for `0 < b < 1` and `t - s ≥ 2`,
removing `(s+b, s+1)` changes the gain by at most `C(p)(1 + log(1/b))`, for `b > 1` and
`t - s ≥ 2b` removing `(s+1, s+b)` by at most `C(p) b`, and the same at the other end. The
constants depend on `V'` and `ρ`. -/
def RemovalBound.Stmt : Prop :=
  ∀ (η : Mollifier) (V' : ℝ), 1 ≤ V' → ∃ C : ℝ → ℝ, (∀ p, 0 < C p) ∧
  ∀ (d v : ℝ), Window V' d v →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (μ : Measure (Plane × Plane)), IsProbabilityMeasure μ →
  ∀ (I : Set ℝ) (s t : ℝ), IsActiveSet I → s < t → ∀ p : ℝ, 1 ≤ p →
    let G := gainOf η d v ξ
    (∀ a b : ℝ, s ≤ a → a < b → b ≤ t → b - a ≤ 4 →
      eLpNorm (fun ω => G I s t μ ω - G (I \ middleHalf a b) s t μ ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C p) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * (G I s t μ ω - G (I \ middleHalf a b) s t μ ω))) ∂P
        ≤ ENNReal.ofReal (C p)) ∧
    (∀ b : ℝ, 0 < b → b < 1 → s + 2 ≤ t →
      eLpNorm (fun ω => G I s t μ ω - G (I \ Set.Ioo (s + b) (s + 1)) s t μ ω)
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C p * (1 + Real.log (1 / b))) ∧
      eLpNorm (fun ω => G I s t μ ω - G (I \ Set.Ioo (t - 1) (t - b)) s t μ ω)
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C p * (1 + Real.log (1 / b)))) ∧
    (∀ b : ℝ, 1 < b → s + 2 * b ≤ t →
      eLpNorm (fun ω => G I s t μ ω - G (I \ Set.Ioo (s + 1) (s + b)) s t μ ω)
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C p * b) ∧
      eLpNorm (fun ω => G I s t μ ω - G (I \ Set.Ioo (t - b) (t - 1)) s t μ ω)
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C p * b))

/-- **Lemma 6.2 (The mass started from a disk).** In units of `R_*`, for `0 < v ≤ 1` and
`T ≥ T₁(d)`, with `D_T(q) = log ∬ 𝒰_q(x) 𝒵_{0,T}(x,y) dx dy`, `γ = γ(v)`, `A = A_v`:
(i) `‖D_T(d√T) - γT‖_p ≤ C(p,d) A(T)` and `‖(D_T(1) - γT)_-‖_p ≤ C(p) A(T)`;
(ii) for `z ≥ 0`,
`P[D_T(d√T) ≥ γT + z A(T - 1/2) - 2 log T - C(1+z)² - C(d)] ≥ ½ e^{-C(1+z)²}`, with `C`
independent of `d`. -/
def DiskMass.Stmt : Prop :=
  ∀ η : Mollifier, ∃ C : ℝ, 0 < C ∧ ∃ Cp : ℝ → ℝ, (∀ p, 0 < Cp p) ∧
  ∀ d : ℝ, 0 < d → ∃ T₁ Cd : ℝ, 0 < Cd ∧ ∃ Cpd : ℝ → ℝ, (∀ p, 0 < Cpd p) ∧
  ∀ v : ℝ, 0 < v → v ≤ 1 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ T : ℝ, T₁ ≤ T →
    let D := diskLog (kernelFlow η (refCutoff v) v ξ) T
    let γ := velocity η (refCutoff v) v P ξ
    let A := twoEndedGrowthSize η (refCutoff v) v P ξ
    (∀ p : ℝ, 1 ≤ p →
      eLpNorm (fun ω => D (d * Real.sqrt T) ω - γ * T) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Cpd p * A T) ∧
      eLpNorm (fun ω => max (γ * T - D 1 ω) 0) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Cp p * A T)) ∧
    ∀ z : ℝ, 0 ≤ z →
      ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2) / 2) ≤
        P {ω | γ * T + z * A (T - 1 / 2) - 2 * Real.log T - C * (1 + z) ^ 2 - Cd ≤
          D (d * Real.sqrt T) ω}

/-- **Theorem C (Fluctuations of the flow).** There is `δ ∈ (0, 1/4)` (and constants depending on
`ρ`; absolute constants `C₁, c₁` in the tails of (b)) such that for every `θ` and every θ-limit
point `Z`, with `R_* = R_*(θ)`:
(a) `C⁻¹(T/S)^δ ≤ A_θ(T)/A_θ(S) ≤ C(T/S)^{1/2-δ}` for `T ≥ S ≥ R_*²`; and for the dilations of
one reference limit point, `C⁻¹e^{δ(θ-θ')} ≤ A_θ(1)/A_{θ'}(1) ≤ Ce^{(1/2-δ)(θ-θ')}` for
`θ ≥ θ' ≥ θ_*`;
(b) the tails of `G = G^{θ,b}_{0,T}(x,y)`, `T > 2b`, and the supremum bound at `b = R_*²`;
(c) `‖G^{θ,b}_{0,T}(0,0) - G_θ(T)‖_p ≤ C(p)(1 + log₊(R_*²/b) + (b/R_*²) 1_{b > R_*²})` for
`T > 2 max(b, R_*²)`;
(d) for `0 < b < 1/2` and `θ ≥ θ₀(b)`:
`C(b)⁻¹A_θ(1) ≤ 1 + Var[G^{θ,b}_{0,1}(0,0)]^{1/2} ≤ C(b)A_θ(1)` and
`‖G^{θ,b}_{0,1}(0,0) - γ₀(1-2b)e^θ‖_p ≤ C(p,b) A_θ(1)`;
(e) for `d > 0`, `D = log Z^θ_{0,1}(B_d × ℝ²)` has the law of `log Z^θ_{0,1}(ℝ² × B_d)`, and for
`θ ≥ θ₀(d)` the four bounds of (e).

The absolute constants `C₁, c₁` of (b) (`01-introduction.tex:195`, "with absolute constants";
from Prop 2.4(iv), whose constants are absolute, `02-setting.tex:200`) are chosen before the
mollifier, as in `Transfer.partBounds.Stmt`; every other constant depends on `ρ`. The second
sentence of (a), "`A_θ(1)` is a function of `θ`", is stated here for the dilations of one
reference limit point; with Tsai's facts it is `Tsai.sizeFunction.Stmt`. -/
def TheoremC.Stmt : Prop :=
  ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
  ∀ η : Mollifier, ∃ δ C c : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 0 < C ∧ 0 < c ∧
  ∃ (Cp : ℝ → ℝ) (Cpα : ℝ → ℝ → ℝ), (∀ p, 0 < Cp p) ∧ (∀ p α, 0 < Cpα p α) ∧
  -- (a), second sentence: one scaling class
  (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
    IsRefLimitPoint η P Z₀ → ∀ θ θ' : ℝ, thetaStar η ≤ θ' → θ' ≤ θ →
      let A1 : ℝ → ℝ := fun θ => flowSize P (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 1
      C⁻¹ * Real.exp (δ * (θ - θ')) ≤ A1 θ / A1 θ' ∧
        A1 θ / A1 θ' ≤ C * Real.exp ((1 / 2 - δ) * (θ - θ'))) ∧
  -- (d), (e): thresholds uniform over limit points
  (∀ b : ℝ, 0 < b → b < 1 / 2 → ∃ θ₀ Cb : ℝ, 0 < Cb ∧ ∃ Cpb : ℝ → ℝ, (∀ p, 0 < Cpb p) ∧
    ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Flow Ω), IsLimitPoint η θ P Z → θ₀ ≤ θ →
      let A := flowSize P Z (unitLength η θ ^ 2) 1
      let G := flowGain Z b 0 1 0 0
      Cb⁻¹ * A ≤ 1 + Real.sqrt (variance G P) ∧ 1 + Real.sqrt (variance G P) ≤ Cb * A ∧
      ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => G ω - gammaZero η θ P Z * (1 - 2 * b) * Real.exp θ)
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpb p * A)) ∧
  (∀ d : ℝ, 0 < d → ∃ θ₀ Cd : ℝ, 0 < Cd ∧ ∃ Cpd : ℝ → ℝ, (∀ p, 0 < Cpd p) ∧
    ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Flow Ω), IsLimitPoint η θ P Z →
      let D : Ω → ℝ := fun ω =>
        Real.log (Z 0 1 ω (Metric.closedBall (0 : Plane) d ×ˢ Set.univ)).toReal
      let γ := gammaZero η θ P Z * Real.exp θ
      let A := flowSize P Z (unitLength η θ ^ 2) 1
      P.map D = P.map (fun ω =>
        Real.log (Z 0 1 ω (Set.univ ×ˢ Metric.closedBall (0 : Plane) d)).toReal) ∧
      (θ₀ ≤ θ →
        (∀ p : ℝ, 1 ≤ p →
          eLpNorm (fun ω => D ω - γ) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpd p * A)) ∧
        Cd⁻¹ * A ≤ 1 + Real.sqrt (variance D P) ∧ 1 + Real.sqrt (variance D P) ≤ Cd * A ∧
        (∀ x : ℝ, 0 ≤ x → P {ω | D ω ≤ γ - x * A} ≤
          ENNReal.ofReal (Cd * Real.exp (-x ^ 2 / Cd))) ∧
        (∀ x : ℝ, 0 ≤ x → x ≤ c * A → ENNReal.ofReal (c * Real.exp (-C * x ^ 2)) ≤
          P {ω | γ + x * A ≤ D ω}))) ∧
  ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsLimitPoint η θ P Z →
    let R2 := unitLength η θ ^ 2
    let A := flowSize P Z R2
    -- (a), first sentence
    (∀ S T : ℝ, R2 ≤ S → S ≤ T →
      C⁻¹ * (T / S) ^ δ ≤ A T / A S ∧ A T / A S ≤ C * (T / S) ^ (1 / 2 - δ)) ∧
    -- (b), tails with absolute constants
    (∀ (b T : ℝ) (x y : Plane), 0 < b → 2 * b < T →
      let G := flowGain Z b 0 T x y
      let sd := 1 + Real.sqrt (variance G P)
      (∫⁻ ω, ENNReal.ofReal (Real.exp (c₁ * |G ω - ∫ ω', G ω' ∂P| / sd)) ∂P) ≤
        ENNReal.ofReal C₁ ∧
      (∀ a a' : ℝ, P {ω | G ω ∈ Set.Icc a a'} ≤ ENNReal.ofReal (C₁ * (1 + (a' - a)) / sd)) ∧
      ConcaveOn ℝ Set.univ
        (fun z => Real.log ((P.prod (expMeasure 1)) {q | z ≤ G q.1 + q.2}).toReal)) ∧
    -- (b), the supremum
    (∀ T α p : ℝ, 2 * R2 < T → 0 < α → 1 ≤ p →
      ∃ M : Ω → ℝ,
        (∀ᵐ ω ∂P, ∀ x y : Plane,
          |flowGain Z R2 0 T (flowRadius P Z R2 T • x) (flowRadius P Z R2 T • y) ω -
            gammaZero η θ P Z * Real.exp θ * T| ≤ M ω * (1 + ‖x‖ + ‖y‖) ^ α) ∧
        eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpα p α * A T)) ∧
    -- (c)
    (∀ b T p : ℝ, 0 < b → 2 * max b R2 < T → 1 ≤ p →
      eLpNorm (fun ω => flowGain Z b 0 T 0 0 ω - flowGain Z R2 0 T 0 0 ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Cp p * (1 + max (Real.log (R2 / b)) 0 + if R2 < b then b / R2 else 0)))

end KPZ.SHF
