module

public import KPZ.Statements.SHF.FreeEnergy

/-!
# The Tsai-conditional layer (SHF paper, (T1)-(T3) and the printed forms that need them)

Source: `paper-shf/sections/02-setting.tex:65-76` ((T1) `T.unique` uniqueness of SHF(θ),
(T2) `T.conv` convergence, (T3) `T.inv` invariance and the scaling (e.scaling)),
`01-introduction.tex:192-194` (Theorem C(a): "`A_θ(1)` is a function of `θ`"),
`01-introduction.tex:232-249` (Theorem D: `γ₀` "does not depend on the mollifier", and
(e.D.exchange)), `06-fluctuations.tex:231` (Theorem 6.3(c));
see also the discussion below (what genuinely needs (T1) and the
axiom check).

`TsaiFacts θ` is an explicit hypothesis, never an axiom: all θ-limit points, for all mollifiers,
have the same finite-dimensional law. It is what Tsai's Theorem 1.3 and Proposition 1.5 give,
together with Tsai's scaling ((T3), Corollary 1.6: a θ-limit point is by definition the dilation
by `R_*(θ)` of a reference limit point, so identifying its law with SHF(θ) uses the scaling
covariance of SHF) and the check that every limit point satisfies the axioms of SHF(θ).
The statements below derive the printed forms from it:
* `Tsai.convergence.Stmt` — the kernels along every sequence of `𝒮(θ)` converge in law (the full
  sequence) to a θ-limit point, whose law is the common law "SHF(θ)";
* `Tsai.velocityLimit.Stmt` — `lim_{v→0} γ(v)` exists and equals `γ₀ e^{-c_ρ}`; this is also
  Theorem 6.3(c), since `p_ρ(v) e^{4π/v} = γ(v)`;
* `Tsai.exchange.Stmt` — (e.D.exchange) of Theorem D(a);
* `Tsai.mollifierIndependence.Stmt` — `γ₀` does not depend on the mollifier (Theorem D);
* `Tsai.sizeFunction.Stmt` — `A_θ(1)` is a function of `θ` (Theorem C(a), second sentence).

Not stated: the identifications with objects defined outside this library (the flow of Berger,
Caravenna and Turchi in Corollary 1.2, Clark–Mian's path measure in Theorem E); they need those
definitions, and the limit-point statements do not use them.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- **Tsai's facts at the parameter `θ`** ((T1)-(T3) for limit points): any two θ-limit
points, for any two mollifiers, have the same finite-dimensional law. Its truth for `θ ≠ θ_*`
uses the scaling (T3) (Tsai, Corollary 1.6) besides (T1), (T2), since a θ-limit point is the
dilation by `R_*(θ)` of a reference limit point. -/
def TsaiFacts (θ : ℝ) : Prop :=
  ∀ (η₁ η₂ : Mollifier) (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (Z₁ : Flow Ω₁) (Z₂ : Flow Ω₂),
    IsLimitPoint η₁ θ P₁ Z₁ → IsLimitPoint η₂ θ P₂ Z₂ →
    SameFddLaw P₁ (flowPairings Z₁) P₂ (flowPairings Z₂)

/-- **Convergence (T2) from `TsaiFacts`.** For `(ε_k, v_k) ∈ 𝒮(θ)` and every sequence of plane
noises, the kernels converge in law along the whole sequence to a θ-limit point. -/
def Tsai.convergence.Stmt : Prop :=
  ∀ θ : ℝ, TsaiFacts θ →
  ∀ (η : Mollifier) (ε v : ℕ → ℝ), IsCriticalSequence η θ ε v → ∀ N : NoiseSequence,
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Flow Ω), IsLimitPoint η θ P Z ∧
      FlowTendsto N.P (fun k => kernelFlow η (ε k) (v k) (N.ξ k)) P Z

/-- **`lim_{v→0} γ(v)` from `TsaiFacts`** ((e.gammastar), Theorem 6.3(c)). The free energy
`γ(v)` of the plane equation in units of `R_*` converges, as `v → 0`, to `γ₀ e^{-c_ρ}` for every
reference limit point (uniformly over the realisations of the noise). -/
def Tsai.velocityLimit.Stmt : Prop :=
  ∀ η : Mollifier, TsaiFacts (thetaStar η) →
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (Z₀ : Flow Ω₀),
    IsRefLimitPoint η P₀ Z₀ →
    let γ := gammaZero η (thetaStar η) P₀ Z₀ * Real.exp (-tuningConst η)
    ∀ e : ℝ, 0 < e → ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ v : ℝ, 0 < v → v < v₀ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      |velocity η (refCutoff v) v P ξ - γ| < e

/-- **(e.D.exchange) from `TsaiFacts`.** With `γ = γ₀ e^{-c_ρ}`: `lim_{v→0} γ(v) = γ`
(`Tsai.velocityLimit.Stmt`), and for every `T ≥ 2` the limit `e(T) = lim_{v→0} E[G_T]/T` exists
(uniformly over the realisations) and `e(T) → γ` as `T → ∞`. -/
def Tsai.exchange.Stmt : Prop :=
  ∀ η : Mollifier, TsaiFacts (thetaStar η) →
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (Z₀ : Flow Ω₀),
    IsRefLimitPoint η P₀ Z₀ →
    let γ := gammaZero η (thetaStar η) P₀ Z₀ * Real.exp (-tuningConst η)
    ∃ eT : ℝ → ℝ, Tendsto eT atTop (𝓝 γ) ∧
    ∀ T : ℝ, 2 ≤ T → ∀ e : ℝ, 0 < e → ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ v : ℝ, 0 < v → v < v₀ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      |meanHeight η (refCutoff v) v P ξ T / T - eT T| < e

/-- **`γ₀` does not depend on the mollifier**, from `TsaiFacts θ` at one `θ` (Theorem D). -/
def Tsai.mollifierIndependence.Stmt : Prop :=
  ∀ θ : ℝ, TsaiFacts θ →
  ∀ (η₁ η₂ : Mollifier) (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (Z₁ : Flow Ω₁) (Z₂ : Flow Ω₂),
    IsRefLimitPoint η₁ P₁ Z₁ → IsRefLimitPoint η₂ P₂ Z₂ →
    gammaZero η₁ (thetaStar η₁) P₁ Z₁ = gammaZero η₂ (thetaStar η₂) P₂ Z₂

/-- **Theorem C(a), second sentence, from `TsaiFacts`** (`01-introduction.tex:194`): "`A_θ(1)` is
a function of `θ`". For a fixed mollifier, the size `A_θ(T) = 1 + Var[G^{θ,R_*²}_{0,T}(0,0)]^{1/2}`
(e.Atheta) is the same for all θ-limit points. (`R_*(θ)` depends on `ρ` through `θ_*`, so the
statement is for one mollifier; the paper's constants and lengths all depend on `ρ`.) With the
bounds for one scaling class in `TheoremC.Stmt`, this gives the printed form. -/
def Tsai.sizeFunction.Stmt : Prop :=
  ∀ (η : Mollifier) (θ : ℝ), TsaiFacts θ →
  ∀ (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (Z₁ : Flow Ω₁) (Z₂ : Flow Ω₂),
    IsLimitPoint η θ P₁ Z₁ → IsLimitPoint η θ P₂ Z₂ →
    ∀ T : ℝ, flowSize P₁ Z₁ (unitLength η θ ^ 2) T = flowSize P₂ Z₂ (unitLength η θ ^ 2) T

end KPZ.SHF
