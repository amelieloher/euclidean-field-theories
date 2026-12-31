module

public import KPZ.Defs.SHF.LimitPoint
public import KPZ.Defs.SHF.MeasureOps
public import KPZ.Defs.StationaryLaw

/-!
# The stationary measures of Theorem A and their limit points (SHF paper, Section 4)

Source: `paper-shf/sections/01-introduction.tex:90-102` (Theorem A),
`04-stationary.tex:8-53` ((e.seq), (O1)-(O4), (e.nu), Proposition 4.1),
`04-stationary.tex:57-63` (Corollary 4.2, two futures), `01-introduction.tex:114-121`
(Definition 1.1: two futures `ν^i_t = Ψ_t(ν₀, Z^i)`).

* `StationarySequence η R`: the data of Theorem A in the original units, for the length
  `R = R_*(θ)`: smoothing lengths `ε_k → 0`, sides `L_k → ∞`, strengths with
  `ε_k e^{2π/v_k} = R` (Theorem A: `v_k = 2π/log(R_*/ε_k)`), torus noises of side `L_k`, and the
  stationary solutions `H^{(k)}` (`KPZ.IsStationarySolution`, normalised by `⟨H_0⟩ = 0`).
* `S.measure k t = ν^{(k)}_t(dx) = exp(H^{(k)}_t(x) - F_{R²}(H^{(k)}_0, 0)) dx`.
* `StationaryObs`: the observables of Theorem A(iii) and Proposition 4.1(iii): the pairings
  `ν_t(g)` (`t ≥ 0`), the heat masses `∫ p_b(y - x) ν_t(dx)` (`t ≥ 0`, any `b`, `y`), and the
  pairings of the flow at times `0 ≤ s < t`.
* `IsEvolutionMap Ψ`: `Ψ t (μ, f)` is jointly measurable in the measure `μ` and in the family `f`
  of flow pairings (product σ-algebra), and depends on `f` only through the tests in `(0, t]`:
  `Ψ_t(ν₀, (Z_{u,u'})_{0<u<u'≤t})` of Proposition 4.1(ii).
* `IsStationaryLimitAlong η θ S φ P ν Z`: along the subsequence `φ`, the measures and the torus
  kernels converge jointly in law to `(ν, Z)` (finite-dimensional laws of `StationaryObs`); `Z`
  is a θ-limit point, and also the limit in law of the plane kernels with the same parameters.
* `IsTwoFutures`: two independent flows `Z1, Z2` with the law of `Z`, independent of a measure
  `μ₀` with the law of `ν₀`, and `ν^i_t = Ψ_t(μ₀, Z^i)` (Definition 1.1, Corollary 4.2).

Departure from print: the paper fixes the flow as SHF(θ) and states convergence along every
subsequence along which `ν^{(k)}_0` converges; here (limit-point route) a further
subsequence is taken, along which the kernels converge too, and the flow is the limit point.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF

/-- The data of Theorem A for the length `R = R_*(θ)`. -/
structure StationarySequence (η : Mollifier) (R : ℝ) where
  /-- The smoothing lengths `ε_k`. -/
  eps : ℕ → ℝ
  /-- The strengths `v_k`. -/
  v : ℕ → ℝ
  /-- The sides `L_k` of the tori. -/
  side : ℕ → ℝ
  eps_pos : ∀ k, 0 < eps k
  v_pos : ∀ k, 0 < v k
  tendsto_eps : Tendsto eps atTop (𝓝 0)
  tendsto_side : Tendsto side atTop atTop
  /-- `ε_k e^{2π/v_k} = R`. -/
  length_eq : ∀ k, lengthOf (eps k) (v k) = R
  /-- The sample spaces. -/
  Ω : ℕ → Type
  m : ∀ k, MeasurableSpace (Ω k)
  P : ∀ k, Measure (Ω k)
  prob : ∀ k, IsProbabilityMeasure (P k)
  /-- The white noises of the tori of sides `L_k`. -/
  ξ : ∀ k, NoiseSpace (ENNReal.ofReal (side k)) → Ω k → ℝ
  white : ∀ k, IsRegularWhiteNoise (ENNReal.ofReal (side k)) (ξ k) (P k)
  /-- The stationary heights. -/
  H : ∀ k, ℝ → Ω k → Height
  stationary : ∀ k, IsStationarySolution η (eps k) (v k) (ξ k) (P k) (H k)

attribute [instance] StationarySequence.m StationarySequence.prob

/-- The measure `exp(H_t(x) - F_{R²}(H_0, 0)) dx` of a height process `H` ((e.nu), Theorem A). -/
def heightMeasure {Ω : Type*} (H : ℝ → Ω → Height) (R t : ℝ) (ω : Ω) : Measure Plane :=
  volume.withDensity fun x =>
    ENNReal.ofReal (Real.exp (H t ω x - smoothedHeight (R ^ 2) (H 0 ω) 0))

/-- `ν^{(k)}_t(dx) = exp(H^{(k)}_t(x) - F_{R²}(H^{(k)}_0, 0)) dx` (Theorem A). -/
def StationarySequence.measure {η : Mollifier} {R : ℝ} (S : StationarySequence η R) (k : ℕ)
    (t : ℝ) (ω : S.Ω k) : Measure Plane :=
  heightMeasure (S.H k) R t ω

/-- The data of Corollary 4.2: a stationary sequence with, for each `k`, a second white noise of
the torus independent of the first, which drives the second future from `H^{(k)}_0`. -/
structure TwoFutureSequence (η : Mollifier) (R : ℝ) extends StationarySequence η R where
  /-- The second noises. -/
  ξ' : ∀ k, NoiseSpace (ENNReal.ofReal (side k)) → Ω k → ℝ
  white' : ∀ k, IsRegularWhiteNoise (ENNReal.ofReal (side k)) (ξ' k) (P k)
  indep' : ∀ k, Indep (noiseSigma (ξ' k) Set.univ) (noiseSigma (ξ k) Set.univ) (P k)

/-- The second future `H^{(k),2}_t`: `H^{(k)}_t` for `t ≤ 0`, and the solution from `H^{(k)}_0`
driven by the second noise for `t > 0`. -/
def TwoFutureSequence.H2 {η : Mollifier} {R : ℝ} (S : TwoFutureSequence η R) (k : ℕ) (t : ℝ)
    (ω : S.Ω k) : Height :=
  open Classical in
  if t ≤ 0 then S.H k t ω else KPZ.flow η (S.eps k) (S.v k) (S.ξ' k) 0 t (S.H k 0 ω) ω

/-- The torus kernels `𝒵^{(k)}` of the `k`-th equation (not summed over the periods). -/
def StationarySequence.kernels {η : Mollifier} {R : ℝ} (S : StationarySequence η R) (k : ℕ) :
    Flow (S.Ω k) :=
  kernelFlow η (S.eps k) (S.v k) (S.ξ k)

/-- The flow tests at nonnegative times `0 ≤ s < t`. -/
def FlowTestNonneg : Type := {q : FlowTest // 0 ≤ q.1.1}

/-- The observables of Theorem A(iii): measure pairings, heat masses, flow pairings. -/
abbrev StationaryObs : Type :=
  (ℝ≥0 × C_c(Plane, ℝ)) ⊕ (ℝ≥0 × ℝ × Plane) ⊕ FlowTestNonneg

/-- The observables of (e.hypH) for a set `F` of times, the hypothesis of Lemma 4.5: the
measure pairings at the times in `F` and the flow pairings. -/
abbrev BasicObsOn (F : Set ℝ≥0) : Type :=
  {q : ℝ≥0 × C_c(Plane, ℝ) // q.1 ∈ F} ⊕ FlowTestNonneg

/-- The values of the observables `BasicObsOn F`. -/
def basicObsOn {Ω : Type*} (F : Set ℝ≥0) (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) :
    BasicObsOn F → Ω → ℝ :=
  Sum.elim (fun q ω => measurePairing (ν q.1.1 ω) q.1.2) (fun q ω => flowPairings Z q.1 ω)

/-- The values of the observables `StationaryObs` on measures `ν_t` and a flow `Z`. -/
def stationaryObs {Ω : Type*} (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) :
    StationaryObs → Ω → ℝ :=
  Sum.elim (fun q ω => measurePairing (ν q.1 ω) q.2)
    (Sum.elim (fun q ω => (heatMass q.2.1 (ν q.1 ω) q.2.2).toReal)
      (fun q ω => flowPairings Z q.1 ω))

/-- An evolution map `Ψ_t(μ, f)`: measurable, and a function of the flow during `(0, t]`
(the pairings `f q` with `0 < s` and `t_q ≤ t`). -/
structure IsEvolutionMap (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) :
    Prop where
  measurable : ∀ t, Measurable (Ψ t)
  local_time : ∀ (t : ℝ≥0) μ (f g : FlowTest → ℝ),
    (∀ q : FlowTest, 0 < q.1.1 → q.1.2.1 ≤ (t : ℝ) → f q = g q) → Ψ t (μ, f) = Ψ t (μ, g)

/-- Along the subsequence `φ`, the stationary measures and the torus kernels of `S` converge
jointly in law to `(ν, Z)`, and `Z` is a θ-limit point, the limit in law of the plane kernels
with the parameters `(ε_{φ k}, v_{φ k})`. -/
def IsStationaryLimitAlong (η : Mollifier) (θ : ℝ) (S : StationarySequence η (unitLength η θ))
    (φ : ℕ → ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) : Prop :=
  IsLimitPoint η θ P Z ∧ IsLimitAlong η (S.eps ∘ φ) (S.v ∘ φ) P Z ∧
    FddTendsto (fun k => S.P (φ k))
      (fun k => stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k))) P
      (stationaryObs ν Z)

/-- The σ-algebra generated by the flow pairings at the tests in `A`. -/
@[instance_reducible]
def flowSigma {Ω : Type*} (Z : Flow Ω) (A : Set FlowTest) : MeasurableSpace Ω :=
  ⨆ q ∈ A, MeasurableSpace.comap (flowPairings Z q) inferInstance

/-- The σ-algebra generated by a random measure (Giry σ-algebra). -/
@[instance_reducible]
def measureSigma {Ω : Type*} (μ : Ω → Measure Plane) : MeasurableSpace Ω :=
  MeasurableSpace.comap μ inferInstance

/-- Two futures of a measure (Definition 1.1, Corollary 4.2): on `(Ω', P')`, a measure `μ₀` with
the law of `ν₀`, two flows `Z1, Z2` with the finite-dimensional laws of `Z`, the three
independent, and `ν^i_t = Ψ_t(μ₀, Z^i)` almost surely. -/
structure IsTwoFutures {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν₀ : Ω → Measure Plane) (Z : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (μ₀ : Ω' → Measure Plane)
    (Z1 Z2 : Flow Ω') (ν1 ν2 : ℝ≥0 → Ω' → Measure Plane) : Prop where
  law_start : P'.map μ₀ = P.map ν₀
  law_one : SameFddLaw P' (flowPairings Z1) P (flowPairings Z)
  law_two : SameFddLaw P' (flowPairings Z2) P (flowPairings Z)
  random_one : IsRandomFlow Z1
  random_two : IsRandomFlow Z2
  measurable_start : Measurable μ₀
  indep_start : Indep (measureSigma μ₀) (flowSigma Z1 Set.univ ⊔ flowSigma Z2 Set.univ) P'
  indep_flows : Indep (flowSigma Z1 Set.univ) (flowSigma Z2 Set.univ) P'
  future_one : ∀ t, ν1 t =ᵐ[P'] fun ω => Ψ t (μ₀ ω, fun q => flowPairings Z1 q ω)
  future_two : ∀ t, ν2 t =ᵐ[P'] fun ω => Ψ t (μ₀ ω, fun q => flowPairings Z2 q ω)

end KPZ.SHF
