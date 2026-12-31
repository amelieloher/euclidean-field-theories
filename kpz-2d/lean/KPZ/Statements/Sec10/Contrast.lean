module

public import KPZ.Statements.Sec10.Defs.Covariance
public import KPZ.Defs.ValueAlong
public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window

/-! # The spatial spread and contrast produced by independent stationary futures -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 10.6 (Two futures).

"There are K,T₀ < ∞ and c > 0 such that for t ≥ T₀, b ∈ {1,t} and l ≥ K𝔯(t),
P[F_b(H¹_t,0)−F_b(H²_t,0) > A(t)] ≥ c."

The two regular future noises are independent of each other and jointly independent of
the measurable stationary input H₀. Only their restrictions after time zero need these
independences. Use a separate plane and the Section 9 two-sided window, with l ≥ 8 finite.
As in the proof take T₀ ≥ 2. -/
def IndependentFutureContrast.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∃ K T₀ c : ℝ, 1 ≤ K ∧ 2 ≤ T₀ ∧ 0 < c ∧
  ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξ₁ ξ₂ : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξ₁ Pl → IsRegularWhiteNoise l ξ₂ Pl →
  ∀ (d v : ℝ), TwoSidedWindow Cw d v →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
  ∀ H₀ : Ωl → Height, Measurable H₀ → Pl.map H₀ = μ →
    let m₁ := noiseSigma ξ₁ (Set.Ici 0 ×ˢ Set.univ)
    let m₂ := noiseSigma ξ₂ (Set.Ici 0 ×ˢ Set.univ)
    Indep m₁ m₂ Pl → Indep (MeasurableSpace.comap H₀ inferInstance) (m₁ ⊔ m₂) Pl →
  ∀ (t b : ℝ), T₀ ≤ t → (b = 1 ∨ b = t) → K * growthRadius η d v P ξ t ≤ l.toReal →
    ENNReal.ofReal c ≤ Pl {ω | twoEndedGrowthSize η d v P ξ t <
      smoothedHeight b (flow η d v ξ₁ 0 t (H₀ ω) ω) 0 -
        smoothedHeight b (flow η d v ξ₂ 0 t (H₀ ω) ω) 0}

/-- Lemma 10.7 (Spread of the maximiser).

"There are K,T₀ < ∞ and c > 0 such that for b ≥ T₀ and l ≥ K𝔯(b),
E[|∫ x m_b(dx)|] ≥ c𝔯(b)."

The expectation is the stationary-law integral. Include the integrability of the position
under the maximiser almost surely in h and that of the norm of its mean under μ.
Use the Section 9 two-sided window and the planar radius, with l ≥ 8 finite and T₀ ≥ 2. -/
def MaximiserMeanSpread.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∃ K T₀ c : ℝ, 1 ≤ K ∧ 2 ≤ T₀ ∧ 0 < c ∧
  ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (d v : ℝ), TwoSidedWindow Cw d v →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
  ∀ b : ℝ, T₀ ≤ b → K * growthRadius η d v P ξ b ≤ l.toReal →
    (∀ᵐ h : Height ∂μ, Integrable id (maximiser b h 0)) ∧
    Integrable (fun h : Height => ‖∫ x, x ∂maximiser b h 0‖) μ ∧
    c * growthRadius η d v P ξ b ≤ ∫ h : Height, ‖∫ x, x ∂maximiser b h 0‖ ∂μ

/-- Proposition 10.8 (Contrast of two futures).

"There are K,T₀ < ∞ and c > 0 such that the following holds for T ≥ 1, 0 ≤ t ≤ T,
z ∈ [−l/2,l/2)² and 1 ≤ p < ∞. If l ≥ K𝔯(T∨2), then
0 ≤ E[Cov(F_T(H_t,0),F_T(H_t,z) | H₀)] ≤ C(p)A(T∨2)²(1+|z|/𝔯(T∨2))^(−p).
If moreover T ≥ T₀ and |z| ≤ c𝔯(T), then E[Cov(F_T(H_T,0),F_T(H_T,z) | H₀)] ≥ cA(T)²."

Use the Section 9 two-sided window and the planar A and 𝔯 with l ≥ 8 finite.
The covariance freezes h and integrates over μ, with joint square integrability and
integrability of the covariances. The torus norm extends the upper bound to arbitrary
lifts; on the centred square it equals the planar norm. The lower bound is stated
on the Euclidean disk and one may take c ≤ 1/4. The conclusion includes the endpoint
increment estimate (10.17) of Section 10.5, also used in Lemma 10.10
at T ≥ 1. Its quadratic error uses the lifted distance and holds for all z. -/
def StationaryCovarianceContrast.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∃ K T₀ c : ℝ, 1 ≤ K ∧ 2 ≤ T₀ ∧
  0 < c ∧ c ≤ 1 / 4 ∧
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
  ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (d v : ℝ), TwoSidedWindow Cw d v →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
  ∀ T : ℝ, 1 ≤ T → K * growthRadius η d v P ξ (max T 2) ≤ l.toReal →
    let A := twoEndedGrowthSize η d v P ξ (max T 2)
    let r := growthRadius η d v P ξ (max T 2)
    let κ := fun t => stationaryMeanCovariance η d v μ Pl ξl t T 0
    (∀ t : ℝ, t ∈ Set.Icc 0 T →
      let V := fun x (h : Height) ω => smoothedHeight T (flow η d v ξl 0 t h ω) x
      (∀ x, MemLp (fun q : Height × Ωl => V x q.1 q.2) 2 (μ.prod Pl)) ∧
      ∀ z : Plane, Integrable (fun h => cov[V 0 h, V z h; Pl]) μ ∧
        0 ≤ κ t z ∧ κ t z ≤ C * A ^ 2 * (1 + torusNorm l z / r) ^ (-p)) ∧
    (∀ z : Plane, κ T 0 - κ T z ≤ C * A ^ 2 * ‖z‖ ^ 2 / r ^ 2) ∧
    (T₀ ≤ T → ∀ z : Plane, ‖z‖ ≤ c * r → c * A ^ 2 ≤ κ T z)

end KPZ
