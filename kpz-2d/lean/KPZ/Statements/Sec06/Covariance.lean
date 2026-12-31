module

public import KPZ.Defs.Measurements
public import KPZ.Defs.WeakExpansion
public import KPZ.Statements.Sec10.Defs.Covariance

/-! First-order identification and the spatially decaying covariance expansion. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KPZ

/-- Lemma 6.9, First order.
At each fixed admissible d,l,t,y, κ_t(y)/u tends to the covariance per unit strength
of the linear equation. The limit is from positive v. -/
def SmoothedCovarianceFirstOrder.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Plane,
      ∀ μ : ℝ → Measure Height,
        (∀ᶠ v in 𝓝[>] (0 : ℝ), IsStationaryLaw η d v l (μ v)) →
      Tendsto (fun v => stationaryMeanCovariance η d v (μ v) P ξ t 1 0 y /
        referenceCoupling η d v) (𝓝[>] 0) (𝓝 (linearSmoothedCovariance η d l t y))

/-- Lemma 6.10, The covariance at one distance.
The coefficients are jointly measurable in time and position, agree at first order with
k_t, and decay to every polynomial order. The cutoff-period comparison uses the central
representative of y; we state it on the half-open fundamental square. The same threshold
works for every decay order, and the bound on the remainder is required when u log ϱ ≤ 1.
The time integral at zero and the joint integral carry integrability for Proposition 6.11. -/
def SmoothedCovarianceExpansion.Stmt : Prop :=
  ∀ (η : Mollifier) (k : ℕ), 1 ≤ k → ∃ u₀ θ α C : ℝ,
  0 < u₀ ∧ 0 < θ ∧ 0 < α ∧ 0 < C ∧
    ∃ (A : ℝ → ℝ≥0∞ → ℕ → ℝ × Plane → ℝ) (B : ℕ → ℝ × Plane → ℝ),
      (∀ j, 1 ≤ j → j ≤ k → Measurable (B j) ∧ ∀ d l, Measurable (A d l j)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ d : ℝ, 0 < d → d ≤ 1 →
        ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ y : Plane,
          A d l 1 (t, y) = linearSmoothedCovariance η d l t y ∧
          ∀ j, 1 ≤ j → j ≤ k →
            |A d l j (t, y) - B j (t, torusRepresentative l y)| ≤
              C * (1 + torusNorm l y) ^ α * (d ^ θ + l.toReal ^ (-θ))) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧
        ∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Plane,
          |B j (t, y)| ≤ Cq * (1 + ‖y‖) ^ (-q) ∧
          ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
            |A d l j (t, y)| ≤ Cq * (1 + torusNorm l y) ^ (-q)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      let κ := fun t y => stationaryMeanCovariance η d v μ P ξ t 1 0 y
      Integrable (fun t => κ t 0) observationTimeLaw ∧
      Integrable (Function.uncurry κ) (observationTimeLaw.prod (volume.restrict (cell l))) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Plane,
        let u := referenceCoupling η d v
        let ϱ := 1 + torusNorm l y
        u * Real.log ϱ ≤ 1 →
        |κ t y -
            ∑ j ∈ Finset.Icc 1 k, u ^ j * A d l j (t, y)| ≤ C * ϱ ^ α * u ^ (k + 1)

end KPZ
