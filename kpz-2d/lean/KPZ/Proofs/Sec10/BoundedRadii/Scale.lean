module

public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window
public import KPZ.Defs.StationaryLaw
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Sec08.Rough.Null
import KPZ.Proofs.Sanity

/-! Uniform bounded-time growth and dilation from observation units to exit units. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedRadiiProof

private theorem growthSize_at_two (η : Mollifier) (d v : ℝ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) :
    twoEndedGrowthSize η d v P ξ 2 = 1 := by
  have he : twoEndedHeight η d v ξ 0 2 0 0 =ᵐ[P] 0 := by
    filter_upwards [Rough.noise_zero_ae hξ] with ω hω
    have h (x y : Plane) : twoEndedMass η d v ξ 0 2 x y ω = 1 := by
      unfold twoEndedMass
      rw [Rough.log_mass_null (by norm_num [show (2 : ℝ) - 1 = 1 by norm_num])]
      simp [hω]
    simp [twoEndedHeight, h]
  rw [twoEndedGrowthSize, variance_congr he]
  simp

/-- On `[2, 2T₀]` the growth size and radius have uniform bounds throughout the window. -/
public theorem bounded_growth (η : Mollifier) (Cw T₀ : ℝ) (hw₁ : 1 ≤ Cw) (hT₀ : 1 ≤ T₀) :
    ∃ B R : ℝ, 1 ≤ B ∧ 1 ≤ R ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ}, IsRegularWhiteNoise ⊤ ξ P →
    ∀ {d v : ℝ}, TwoSidedWindow Cw d v →
    ∀ s ∈ Icc 2 (2 * T₀), twoEndedGrowthSize η d v P ξ s ≤ B ∧
      1 ≤ growthRadius η d v P ξ s ∧ growthRadius η d v P ξ s ≤ R := by
  obtain ⟨a, C, ha, hC⟩ := growthUpperBound η Cw hw₁
  let B := max 1 C * T₀
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (le_max_left ..) hT₀
  let R := Real.sqrt (2 * T₀ * B)
  have hR : 1 ≤ R := by
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).2
    have h := one_le_mul_of_one_le_of_one_le hT₀ hB
    nlinarith only [h]
  refine ⟨B, R, hB, hR, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs
  have hg := hC Ω P ξ hξ d v hw 2 s le_rfl hs.1
  rw [growthSize_at_two η d v hξ.toIsWhiteNoise, div_one] at hg
  have hs₁ : 1 ≤ s / 2 := by linarith only [hs.1]
  have hs₀ : 0 ≤ s / 2 := zero_le_one.trans hs₁
  have hA : twoEndedGrowthSize η d v P ξ s ≤ B := by
    calc
      _ ≤ C * (s / 2) ^ a := hg
      _ ≤ max 1 C * (s / 2) ^ a := mul_le_mul_of_nonneg_right (le_max_right ..)
        (Real.rpow_nonneg hs₀ _)
      _ ≤ max 1 C * (s / 2) := by
        gcongr
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hs₁ (show a ≤ 1 by linarith only [ha])
      _ ≤ B := mul_le_mul_of_nonneg_left (by linarith only [hs.2])
        (zero_le_one.trans (le_max_left ..))
  refine ⟨hA, ?_, ?_⟩
  · rw [growthRadius]
    have hA₁ := one_le_twoEndedGrowthSize η v P d ξ s
    have hs' : 1 ≤ s := by linarith only [hs.1]
    have h := one_le_mul_of_one_le_of_one_le hs' hA₁
    exact (Real.le_sqrt (by norm_num) (zero_le_one.trans h)).2 (by simpa using h)
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul hs.2 hA (zero_le_one.trans (one_le_twoEndedGrowthSize η v P d ξ s))
      (by positivity)

private noncomputable def dilate (a : ℝ) (h : Height) : Height :=
  h.comp ⟨fun x => a • x, by fun_prop⟩

private theorem measurable_dilate (a : ℝ) : Measurable (dilate a) :=
  (ContinuousMap.continuous_precomp _).measurable

/-- Recover a stationary law in exit units from the law in observation units. -/
public theorem stationary_exit_units (η : Mollifier) {l' : ℝ≥0∞} (hlt' : l' < ⊤)
    {d v a : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (ha : 0 < a)
    (hdl : ENNReal.ofReal (d / a) ≤ l') {μ' : Measure Height}
    (hμ' : IsStationaryLaw η (d / a) v l' μ') :
    let l := l' * ENNReal.ofReal a
    ∃ μ : Measure Height, IsStationaryLaw η d v l μ ∧
      μ.map (fun h : Height => h.comp ⟨fun x => a • x, by fun_prop⟩) = μ' := by
  intro l
  let μ := μ'.map (dilate a⁻¹)
  have hunit := Foundations.stationaryUnits η (d / a) v l' (div_pos hd ha) hv hdl hlt'
    μ' hμ' a⁻¹ (inv_pos.mpr ha)
  have hd' : d / a / a⁻¹ = d := by rw [div_inv_eq_mul, div_mul_cancel₀ _ ha.ne']
  have hl' : l' / ENNReal.ofReal a⁻¹ = l := by
    rw [ENNReal.ofReal_inv_of_pos ha, div_eq_mul_inv, inv_inv]
  rw [hd', hl'] at hunit
  refine ⟨μ, hunit, ?_⟩
  change (μ'.map (dilate a⁻¹)).map (dilate a) = μ'
  rw [Measure.map_map (measurable_dilate a) (measurable_dilate a⁻¹)]
  have he : dilate a ∘ dilate a⁻¹ = id := by
    funext h
    ext x
    change h (a⁻¹ • (a • x)) = h x
    rw [← mul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  rw [he, Measure.map_id]

end KPZ.BoundedRadiiProof
