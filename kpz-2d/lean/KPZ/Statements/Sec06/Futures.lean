module

public import KPZ.Defs.TrialOperators

/-! The two-future operators acting on the common initial law. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 6.7, The futures.
For observations without extra initial positions, the observation is given to order K
by the stated maps from A₀ in the common weak window. The maps are chosen before v
and the noise. Their action on factorised tests is the product of the two trials
and the retained initial test (as in the proof of Lemma 6.7), with the formal height-degree
factorials. This fixes the operators for the path description of Theorem 6.4. The value on the
free input is given by the degree-zero action, which uses only free transfers. -/
def ObservationFuturesExpansion.Stmt : Prop :=
  ∀ (η : Mollifier) (K n : ℕ), ∃ c₀ u₀ C : ℝ, 0 < c₀ ∧ 0 < u₀ ∧ 0 < C ∧
    ∃ α : ℕ → ℕ → ℕ → ℝ, (∀ m r, 3 ≤ α m r 0 ∧ StrictMono (α m r)) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N → ∀ n₀ n₁ n₂ r₁ r₂ : ℕ,
    let shape : ObservationShape := ⟨n₀, 0, n₁, n₂, r₁, r₂⟩
    shape.size ≤ n →
    let m := n₀ + n₁ + n₂
    let D₁ := fun q => Real.exp (-(α n₁ r₁ q * N))
    let D₂ := fun q => Real.exp (-(α n₂ r₂ q * N))
    ∃ (b : ℕ → ℕ → ℕ → ℝ)
      (O : (a : ℕ) → PositionMeasures (m+2*a) →ₗ[ℝ] PositionMeasures m),
      (∀ q₁ q₂ a, a ≤ K → q₁ + q₂ ≤ K →
        |b q₁ q₂ a| ≤ C * (1 + N) ^ C ∧
        (a < q₁ + q₂ → b q₁ q₂ a = 0) ∧
        ((∀ h < q₁, 2 * d ≤ D₁ h) → (∀ h < q₂, 2 * d ≤ D₂ h) →
          b q₁ q₂ a = ∑ j ∈ Finset.range (a+1),
            annularTrialCoefficient 1 D₁ q₁ j * annularTrialCoefficient 1 D₂ q₂ (a-j))) ∧
      (∀ v : ℝ, WeakCoupling η u₀ d v → referenceCoupling η d v * (1+N) ≤ c₀ →
        ∀ q₁ q₂ : ℕ, q₁ + q₂ ≤ K →
          |(∏ h ∈ Finset.range q₁, trialStrength η d v (D₁ h)) *
              (∏ h ∈ Finset.range q₂, trialStrength η d v (D₂ h)) -
              ∑ a ∈ Finset.range (K+1), referenceCoupling η d v ^ a * b q₁ q₂ a| ≤
            C * (1+N) ^ C * referenceCoupling η d v ^ (K+1)) ∧
      (∀ a ≤ K, ∀ ν : PositionMeasures (m+2*a), IsProjectedMeasure l ν →
        IsProjectedMeasure l (O a ν) ∧
        weightedVariation 1 (O a ν) ≤ ENNReal.ofReal (C * (1+N) ^ C) * weightedVariation 1 ν ∧
        ∀ (f₀ : (Fin n₀ → Plane) → ℝ) (f₁ : (Fin n₁ → Plane) → ℝ)
          (f₂ : (Fin n₂ → Plane) → ℝ),
          Measurable f₀ → IsPeriodicTest l f₀ → (∀ X, |f₀ X| ≤ 1) →
          Measurable f₁ → IsPeriodicTest l f₁ → (∀ X, |f₁ X| ≤ 1) →
          Measurable f₂ → IsPeriodicTest l f₂ → (∀ X, |f₂ X| ≤ 1) →
          integrateSigned (O a ν)
            (fun X => f₀ (fun j => X ⟨j, by dsimp [m]; omega⟩) *
              f₁ (fun j => X ⟨n₀ + j, by dsimp [m]; omega⟩) *
              f₂ (fun j => X ⟨n₀ + n₁ + j, by dsimp [m]; omega⟩)) =
            (Nat.factorial r₁ : ℝ) * Nat.factorial r₂ *
            ∑ q₁ ∈ Finset.range (a+1), ∑ q₂ ∈ Finset.range (a+1),
              if h : q₁ + q₂ ≤ a then
                b q₁ q₂ a * integrateSigned ν (fun X =>
                  f₀ (fun j => X ⟨j, by dsimp [m]; omega⟩) *
                  profileTrialTest η d l 1 D₁ f₁ q₁ T r₁
                    (fun j => X ⟨n₀ + j, by dsimp [m]; omega⟩) *
                  profileTrialTest η d l 1 D₂ f₂ q₂ T r₂
                    (fun j => X ⟨n₀ + n₁ + 2*q₁ + j, by dsimp [m]; omega⟩))
              else 0) ∧
      (∀ B : PositionMeasures (m+2*0), IsProjectedMeasure l B →
        (∀ f : (Fin m → Plane) → ℝ, Measurable f → IsPeriodicTest l f → (∀ X, |f X| ≤ 1) →
          integrateSigned B f =
            ∫ X, f X ∂Measure.pi (fun _ : Fin m => observationFreeLaw T 0)) →
        ∀ f : (Fin m → Plane) → ℝ, Measurable f → IsPeriodicTest l f → (∀ X, |f X| ≤ 1) →
          integrateSigned (O 0 B) f = observationFreeIntegral l T shape f) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        ∀ v : ℝ, WeakCoupling η u₀ d v → referenceCoupling η d v * (1+N) ≤ c₀ →
        ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
        ∀ (B : (a : ℕ) → PositionMeasures (m+2*a)),
          (∀ a ≤ K, IsStationarySampleLaw μ l (1+T) (B a)) →
          ∃ ν : PositionMeasures m, IsObservation η d v μ P ξ T shape ν ∧
          weightedVariation 1 (ν - ∑ a ∈ Finset.range (K+1),
            referenceCoupling η d v ^ a • O a (B a)) ≤
            ENNReal.ofReal (C * (1+N) ^ C * (referenceCoupling η d v ^ (K+1) +
              referenceCoupling η d v * Real.exp (-(N : ℝ))))

end KPZ
