module

public import KPZ.Defs.Observation.DynamicWeak
public import KPZ.Defs.StationaryLinear
public import Mathlib.Probability.Moments.Covariance

/-!
# Lemma 7.3 of paper 1: the linear test

`paper-weak/sections/07-dynamics.tex:254-270`, Lemma 7.3 (`l.ou`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Weak

/-- **Lemma 7.3 of paper 1** (`paper-weak/sections/07-dynamics.tex:254-270`).
(i) Let N > 0 and let H be a stationary solution, modulo constants, of the linear equation
dH = (N/2)ΔH dt + dW. Then E[∫f₁H₀ ∫f₁H_t] = (v/N)𝒞(Nt) for t ≥ 0. So the variance of ∫f₁H₀ is
(v/N)𝒞(0), its mean square increment over the time τ is (2v/N)(𝒞(0) − 𝒞(Nτ)), and the ratio of
Section 3.2 is 𝓡(N) = 2(1 − 𝒞(Nτ)/𝒞(0)). The function 𝓡 is continuous and strictly increasing,
and it maps (0, ∞) onto (0, 2).
(ii) There is C, depending only on ρ, such that for ε ≤ 1 ≤ L, 0 ≤ t ≤ 2 and 0 ≤ j ≤ 3:
|𝒞^{(j)}(t)| ≤ C, |𝒞^{(j)}_{ε,L}(t) − 𝒞^{(j)}_{0,∞}(t)| ≤ C(ε² + L^{−1}), 𝒞(0) ≥ 1/C and
−𝒞'(t) ≥ 1/C.

Lean form.
* Radius one: d = ε ∈ (0, 1], l = L ∈ [1, ∞); C depends on the mollifier η.
* The linear height is the stationary linear field at unit strength and rate N driven by the
  noise ξ (`KPZ.stationaryHeatHeight η d N ξ`), multiplied by √v, as in the combined paper
  (`KPZ.DirectionalLinearCovariance.partField.Stmt`). f₁ = ∂₁(ρ_ε ⋆ f) is
  `KPZ.Weak.slopeFunction η d 0`, periodised and integrated over the cell.
* The second moments of (i) are written as covariances and variances (the linear field has mean
  zero; the combined paper uses the same encoding). The ratio is the variance of the increment over the
  variance; it is the value `KPZ.Weak.rateFunction` that defines 𝓡.
* Derivatives of 𝒞 are taken within [0, ∞), as in the combined paper. -/
def LinearTest.Stmt : Prop :=
  ∀ η : Mollifier,
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ v N : ℝ, 0 < v → 0 < N →
      let F := fun t ω => Real.sqrt v * ∫ x in cell l,
        periodize l (slopeFunction η d 0) x * stationaryHeatHeight η d N ξ t ω x
      (∀ t, MemLp (F t) 2 P) ∧
      (∀ t, 0 ≤ t → covariance (F 0) (F t) P = (v / N) * linearCovariance η d l (N * t)) ∧
      variance (F 0) P = (v / N) * linearCovariance η d l 0 ∧
      ∀ τ, 0 < τ →
        variance (F τ - F 0) P =
          (2 * v / N) * (linearCovariance η d l 0 - linearCovariance η d l (N * τ)) ∧
        variance (F τ - F 0) P / variance (F 0) P = rateFunction η d l τ N) ∧
    (∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ τ : ℝ, 0 < τ →
      ContinuousOn (rateFunction η d l τ) (Set.Ioi 0) ∧
      StrictMonoOn (rateFunction η d l τ) (Set.Ioi 0) ∧
      rateFunction η d l τ '' Set.Ioi 0 = Set.Ioo 0 2) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      let f := linearCovariance η d l
      let g := planeLinearCovariance η
      C⁻¹ ≤ f 0 ∧ (∀ t ∈ Set.Icc (0 : ℝ) 2, C⁻¹ ≤ -derivWithin f (Set.Ici 0) t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 2, ∀ j ≤ 3,
        |iteratedDerivWithin j f (Set.Ici 0) t| ≤ C ∧
        |iteratedDerivWithin j f (Set.Ici 0) t - iteratedDerivWithin j g (Set.Ici 0) t| ≤
          C * (d ^ 2 + l.toReal⁻¹)

end KPZ.Weak
