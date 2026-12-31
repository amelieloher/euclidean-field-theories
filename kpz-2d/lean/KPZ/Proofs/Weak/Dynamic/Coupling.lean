module

public import KPZ.Proofs.Weak.Dynamic.Bridge
import KPZ.Proofs.Sec07.Covariance.Series

/-!
# The paper-1 effective noise, diffusivity, nonlinearity and coupling at ν = δ_τ

With ψ = η_{1/4} (`KPZ.Weak.testBump`) and the law δ_τ of observation times:
* the equation (3.6) for Ñ is the original paper's characterisation of the rate (`isDynamicRate_iff`);
* Q̃ is the original paper's noise coefficient (`dynamicNoise_eq`);
* s is a limit of 𝒜/v² iff it is the original paper's skew normalisation (`isAsymmetryLimit_iff`);
* Λ is the original paper's nonlinearity (`dynamicNonlinearity_eq`) and g̃ = 2π g^dir, since paper 1 drops
  the factor 1/(2π) of the original paper (`dynamicCoupling_eq`).
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace KPZ.Weak



/-- At δ_τ the original paper's linear energy is (2/N)(𝒞(0) − 𝒞(Nτ)). -/
theorem linearDirectionalEnergy_dirac (η : Mollifier) (d : ℝ) {l : ℝ≥0∞} (hlt : l < ⊤)
    (τ N : ℝ) :
    Observation.linearDirectionalEnergy (Measure.dirac τ) η (testBump η) d l N =
      (2 / N) * (linearCovariance η d l 0 - linearCovariance η d l (N * τ)) := by
  rw [Observation.linearDirectionalEnergy, integral_dirac, linearCovariance_eq η d hlt]

/-- 𝒞(0) > 0, uniformly: 𝒞(0) ≥ b > 0 for d ≤ 1 ≤ l. -/
theorem linearCovariance_zero_lower (η : Mollifier) :
    ∃ b : ℝ, 0 < b ∧ ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      b ≤ linearCovariance η d l 0 := by
  obtain ⟨b, hb, h⟩ := Covariance.covariance_lower η (testBump η)
  refine ⟨b, hb, fun d hd l hl hlt => ?_⟩
  rw [← linearCovariance_eq η d hlt]
  exact (h d hd l hl hlt).1

/-- 𝓡(N) is the ratio of the original paper's linear energy at δ_τ to the variance 𝒞(0)/N, for N ≠ 0. -/
theorem rateFunction_eq (η : Mollifier) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) (τ : ℝ) {N : ℝ} (hN : N ≠ 0) :
    rateFunction η d l τ N =
      Observation.linearDirectionalEnergy (Measure.dirac τ) η (testBump η) d l N /
        (directionalCovariance η (testBump η) d l 0 / N) := by
  obtain ⟨b, hb, h⟩ := linearCovariance_zero_lower η
  have hC : linearCovariance η d l 0 ≠ 0 := (hb.trans_le (h d hd l hl hlt)).ne'
  rw [linearDirectionalEnergy_dirac η d hlt, linearCovariance_eq η d hlt, rateFunction]
  field_simp

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

/-- E[(X_1(H_τ) − X_1(H_0))²] is the original paper's diagonal energy of X_1 at δ_τ. -/
theorem meanSquareChange_slope_eq (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 ≤ v) (hl : 1 ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {τ : ℝ} (hτ : 0 < τ) :
    meanSquareChange η d v τ μ P ξ (slopeTest η d l 0) =
      Observation.energyPairing (Measure.dirac τ) η d v μ P ξ (directionalHeightTest η (testBump η) d l 0)
        (directionalHeightTest η (testBump η) d l 0) := by
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.2 hd.2).trans hl
  obtain ⟨hm, ⟨M, hM₀, hM⟩, hinv⟩ :=
    tests_regular η hd hl hlt (slopeTest η d l 0) (Or.inr ⟨0, rfl⟩)
  rw [meanSquareChange_eq hd.1 hv hdl hlt hξ hμ hτ hm hM₀ hM hinv, slopeTest_eq]

/-- The equation (3.6) for Ñ is the original paper's characterisation of the rate at δ_τ. -/
theorem isDynamicRate_iff (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 ≤ v) (hl : 1 ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {τ : ℝ} (hτ : 0 < τ) (N : ℝ) :
    IsDynamicRate η d v τ μ P ξ N ↔
      Observation.IsDirectionalRate (Measure.dirac τ) η (testBump η) d v μ P ξ N := by
  unfold IsDynamicRate Observation.IsDirectionalRate
  rw [meanSquareChange_slope_eq hd hv hl hlt hξ hμ hτ, slopeTest_eq]
  constructor
  · rintro ⟨hN, h⟩
    exact ⟨hN, by rw [← h, rateFunction_eq η hd hl hlt τ hN.ne']⟩
  · rintro ⟨hN, h⟩
    exact ⟨hN, by rw [h, rateFunction_eq η hd hl hlt τ hN.ne']⟩

/-- Q̃ is the original paper's noise coefficient at δ_τ, for v > 0. -/
theorem dynamicNoise_eq (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v) (hl : 1 ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {τ : ℝ} (hτ : 0 < τ) :
    dynamicNoise η d v τ μ P ξ = Observation.directionalNoise (Measure.dirac τ) η (testBump η) d v μ P ξ := by
  unfold dynamicNoise Observation.directionalNoise
  rw [meanSquareChange_slope_eq hd hv.le hl hlt hξ hμ hτ, linearDirectionalEnergy_dirac η d hlt,
    one_mul, div_one, mul_assoc 2 v, mul_left_comm 2 v, mul_div_mul_left _ _ hv.ne']

/-- s is a limit of 𝒜/v² as v → 0 iff it is the original paper's skew normalisation at δ_τ. -/
theorem isAsymmetryLimit_iff (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) :
    IsAsymmetryLimit η d τ P ξ s ↔ Observation.IsSkewNormalization (Measure.dirac τ) η (testBump η) d P ξ s := by
  have key (μ : ℝ → Measure Height) (hμ : ∀ᶠ v in 𝓝[>] (0 : ℝ), IsStationaryLaw η d v l (μ v)) :
      (fun v => asymmetry η d v τ (μ v) P ξ / v ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
        fun v => Observation.directionalSkew (Measure.dirac τ) η (testBump η) d v (μ v) P ξ / v ^ 2 := by
    filter_upwards [hμ, self_mem_nhdsWithin] with v hv hv₀
    rw [asymmetry_eq hd (le_of_lt hv₀) hl hlt hξ hv hτ]
  constructor
  · intro h μ hμ
    exact (h μ hμ).congr' (key μ hμ)
  · intro h μ hμ
    exact (h μ hμ).congr' (key μ hμ).symm

/-- Λ is the original paper's nonlinearity at δ_τ, for v > 0. -/
theorem dynamicNonlinearity_eq (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v) (hl : 1 ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    dynamicNonlinearity η d v τ μ P ξ s =
      Observation.directionalNonlinearity (Measure.dirac τ) η (testBump η) d v μ P ξ s := by
  unfold dynamicNonlinearity Observation.directionalNonlinearity
  rw [asymmetry_eq hd hv.le hl hlt hξ hμ hτ.le, dynamicNoise_eq hd hv hl hlt hξ hμ hτ]

/-- g̃ = 2π g^dir at δ_τ, for v > 0: paper 1 drops the factor 1/(2π) of the original paper. -/
theorem dynamicCoupling_eq (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v) (hl : 1 ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {τ : ℝ} (hτ : 0 < τ) (s N : ℝ) :
    dynamicCoupling η d v τ μ P ξ s N =
      2 * Real.pi * Observation.directionalCoupling (Measure.dirac τ) η (testBump η) d v μ P ξ s N := by
  unfold dynamicCoupling Observation.directionalCoupling
  rw [dynamicNonlinearity_eq hd hv hl hlt hξ hμ hτ, dynamicNoise_eq hd hv hl hlt hξ hμ hτ,
    mul_div_assoc', mul_div_mul_left _ _ (by positivity : (2 * Real.pi) ≠ 0)]

end KPZ.Weak
