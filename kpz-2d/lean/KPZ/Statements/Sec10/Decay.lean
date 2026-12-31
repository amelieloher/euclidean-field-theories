module

public import KPZ.Statements.Sec10.Defs.Covariance
public import KPZ.Statements.Window

/-! # Decay of the smoothed covariance over bounded times -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 8.12 (Decay of covariances at bounded times).

"Let (d,v) ∈ 𝔉(C₀) with d ≤ 1, let 1 ≤ l < ∞ and 0 < p < ∞, and let H₀ have law μ.
For 0 ≤ t ≤ 1 and z ∈ ℝ²,
|E[Cov(F₁(H_t,0), F₁(H_t,z) | H₀)]| ≤ C(p)(1+|z|ₗ)^(−p)."

The covariance freezes the initial height and is taken over the noise; it is then integrated
over μ (`FutureLaw`). The heights are jointly square integrable for the product of μ and P, and
the inner covariance is integrable over μ. The position z is a lift; `torusNorm` is the
distance to the period lattice. -/
def BoundedCovarianceDecay.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ p : ℝ), 1 ≤ C₀ → 0 < p → ∃ C : ℝ, 0 < C ∧
  ∀ (l : ℝ≥0∞), 1 ≤ l → l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (d v : ℝ), Window C₀ d v → d ≤ 1 →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
  ∀ t : ℝ, t ∈ Set.Icc 0 1 → ∀ z : Plane,
    let V := fun x (h : Height) ω => smoothedHeight 1 (flow η d v ξ 0 t h ω) x
    (∀ x, MemLp (fun q : Height × Ω => V x q.1 q.2) 2 (μ.prod P)) ∧
    Integrable (fun h => cov[V 0 h, V z h; P]) μ ∧
    |stationaryMeanCovariance η d v μ P ξ t 1 0 z| ≤ C * (1 + torusNorm l z) ^ (-p)

end KPZ
