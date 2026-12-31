module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Defs.Sec09a.Setting
public import Mathlib.Probability.Distributions.Exponential

/-!
# Statements: bounds for the reference flow (SHF paper, Proposition 2.4)

Source: `paper-shf/sections/02-setting.tex:176-197` (Proposition 2.4 `p.transfer`), proof at
`02-setting.tex:199-213`.

Conventions as in `KPZ.Statements.SHF.KernelLimit`. For a reference limit point `Z`:
`G^*_T = flowGain Z 1 0 T 0 0`, `A_*(T) = flowSize P Z 1 T`, `𝔯_*(T) = flowRadius P Z 1 T`,
`γ_* = flowFreeEnergy P Z 1`. For the equation at strength `v` (units of `R_*`):
`E[G_T] = KPZ.meanHeight`, `A_v(T) = KPZ.twoEndedGrowthSize` (`T ≥ 2`), `γ(v) = KPZ.velocity`.

Departures from print: the constants `δ, T₀, C, c` come first and serve every
reference limit point. In (i) and (ii), "as `v → 0`" is read along a sequence of strengths along
which the kernels converge to `Z`; the existence of `lim_{v→0} γ(v)` along all `v → 0` is not
claimed (it needs (T1): `KPZ.SHF.Tsai.velocityLimit.Stmt`). In (ii) the identity of the two
limits is: `γ(v_k) → γ_*` along such sequences, and `E[G^*_T]/T → γ_*`. In (iv) the independent
exponential is the second coordinate of `Ω × ℝ` under `P ⊗ Exp(1)`, and the intervals are the
closed intervals `[a, b]`. In (vi) the supremum over `x, y` is written as a bound by a random
variable `M` with `‖M‖_p ≤ C(p, α) A_*(T)`.

Not restated: the last sentence of Proposition 2.4
(`02-setting.tex:196`), "(iii)-(vi) hold for the equation on the plane in units of `R_*`, with
`A_v`, `𝔯_v` and `γ(v)`, uniformly in `0 < v ≤ 1`". These are the cited results of paper 2
(Theorem A, Lemma 4.1, Corollary 5.21, Corollary 7.3), stated in `KPZ.Statements.Strong.*`
(e.g. `KPZ.Strong.TheoremA.Stmt`, `Statements/Strong/BoxPlane.lean` for Corollary 7.3); a proof
that needs them (Lemma 6.2) cites those statements directly.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- **Proposition 2.4(i), (ii) along a sequence.** Along strengths `v_k → 0` along which the
kernels converge to `Z`: for `T ≥ 2`, `E[G_T] → E[G^*_T]`, `A_{v_k}(T) → A_*(T)`,
`𝔯_{v_k}(T) → 𝔯_*(T)`, and `γ(v_k) → γ_*`. -/
def Transfer.partSequence.Stmt : Prop :=
  ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
  ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsRandomFlow Z →
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z →
    (∀ T : ℝ, 2 ≤ T →
      Tendsto (fun k => meanHeight η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T) atTop
        (𝓝 (∫ ω, flowGain Z 1 0 T 0 0 ω ∂P)) ∧
      Tendsto (fun k => twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T) atTop
        (𝓝 (flowSize P Z 1 T)) ∧
      Tendsto (fun k => Real.sqrt
          (T * twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T)) atTop
        (𝓝 (flowRadius P Z 1 T))) ∧
    Tendsto (fun k => velocity η (refCutoff (v k)) (v k) (N.P k) (N.ξ k)) atTop
      (𝓝 (flowFreeEnergy P Z 1))

/-- **Proposition 2.4(ii)-(vi) for every reference limit point**, with constants depending only
on `ρ`: `δ ∈ (0, 1/4)`, `T₀ ≥ 2`, `C, c > 0`; absolute constants `C₁, c₁` in (iv) and `C(p, α)`
in (vi). -/
def Transfer.partBounds.Stmt : Prop :=
  (∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
    ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Flow Ω), IsRefLimitPoint η P Z → ∀ q : SmoothingTriple, ∀ x y : Plane,
      let G := flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y
      let A := 1 + Real.sqrt (variance G P)
      ConcaveOn ℝ Set.univ
          (fun z => Real.log ((P.prod (expMeasure 1)) {p | z ≤ G p.1 + p.2}).toReal) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (c₁ * |G ω - ∫ ω', G ω' ∂P| / A)) ∂P) ≤
        ENNReal.ofReal C₁ ∧
      ∀ a b : ℝ, P {ω | G ω ∈ Set.Icc a b} ≤ ENNReal.ofReal (C₁ * (1 + (b - a)) / A)) ∧
  ∀ η : Mollifier, ∃ δ T₀ C c : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 2 ≤ T₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Cpα : ℝ → ℝ → ℝ, (∀ p α, 0 < Cpα p α) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω),
      IsRefLimitPoint η P Z →
      let γ := flowFreeEnergy P Z 1
      let A := flowSize P Z 1
      -- (ii)
      Tendsto (fun T : ℝ => (∫ ω, flowGain Z 1 0 T 0 0 ω ∂P) / T) atTop (𝓝 γ) ∧
      -C ≤ γ ∧ γ ≤ -c ∧
      (∀ T : ℝ, 2 ≤ T →
        -C ≤ γ * T - ∫ ω, flowGain Z 1 0 T 0 0 ω ∂P ∧
        γ * T - ∫ ω, flowGain Z 1 0 T 0 0 ω ∂P ≤ C * min (A T) (T ^ (3 / 5 : ℝ))) ∧
      -- (iii)
      (∀ S T : ℝ, 1 ≤ S → S ≤ T →
        C⁻¹ * (T / S) ^ δ ≤ A T / A S ∧ A T / A S ≤ C * (T / S) ^ (1 / 2 - δ)) ∧
      -- (v)
      (∀ T z : ℝ, T₀ ≤ T → 0 ≤ z →
        ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2)) ≤
          P {ω | γ * T + z * A T ≤ flowGain Z 1 0 T 0 0 ω}) ∧
      -- (vi)
      (∀ T α p : ℝ, 2 ≤ T → 0 < α → 1 ≤ p →
        ∃ M : Ω → ℝ,
          (∀ᵐ ω ∂P, ∀ x y : Plane,
            |flowGain Z 1 0 T (flowRadius P Z 1 T • x) (flowRadius P Z 1 T • y) ω - γ * T| ≤
              M ω * (1 + ‖x‖ + ‖y‖) ^ α) ∧
          eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpα p α * A T))

end KPZ.SHF
