module

public import KPZ.Defs.StationaryLaw
public import KPZ.Proofs.SHF.TheoremA.KPZUnits
import KPZ.Proofs.Foundations.Weight.Isometry
import KPZ.Proofs.Foundations.Weight.Profile
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Flow.WholeLine.Solution
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Common.CellDilation
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-!
# A stationary solution in another unit of length

For `R > 0` and a stationary solution `H` of (2.2) with cutoff `d` on `𝕋_l` driven by `ξ`, the
height `H'_t(x) = H_{R² t}(R x)` is a stationary solution with cutoff `d / R` on `𝕋_{l/R}`,
driven by the image noise `unitNoiseOf R ξ` (`02-setting.tex:47-53`, Lemma 2.1, as used in
`04-stationary.tex:7`: "in the unit of length `R` the equation has the parameters
`(ε_k/R, v_k)` on the torus of side `L_k/R`").

* `isRegularWhiteNoise_unit`: the image noise is a regular white noise (`MapNoise`,
  `SpaceTimeMaps`).
* `noiseSigma_le_unit`: the noise of `ξ` in a region `A` is a function of the image noise in the
  image region, since `ξ` is itself the image of `unitNoiseOf R ξ` under the inverse change.
* `isStationarySolution_unit`: the main statement; the equation is `isKPZSolution_unit`, the
  laws are `StationaryUnits`, the flow is `FlowTransform`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.TheoremAProof

theorem div_ofReal_div_ofReal_inv {l : ℝ≥0∞} {R : ℝ} (hR : 0 < R) :
    l / ENNReal.ofReal R / ENNReal.ofReal R⁻¹ = l := by
  rw [ENNReal.ofReal_inv_of_pos hR, div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hR).ne' ENNReal.ofReal_ne_top, mul_one]

theorem unit_maps {l : ℝ≥0∞} (hl : 0 < l) {R : ℝ} (hR : 0 < R) :
    Measurable (spaceTimeUnitChange R) ∧
      (spaceTimeMeasure l).map (spaceTimeUnitChange R) =
        ENNReal.ofReal ((R⁻¹ ^ 2) ^ 2)⁻¹ • spaceTimeMeasure (l / ENNReal.ofReal R) :=
  (spaceTimeMaps l hl).2.2 R hR

theorem unit_maps_inv {l : ℝ≥0∞} (hl : 0 < l) {R : ℝ} (hR : 0 < R) :
    Measurable (spaceTimeUnitChange R⁻¹) ∧
      (spaceTimeMeasure (l / ENNReal.ofReal R)).map (spaceTimeUnitChange R⁻¹) =
        ENNReal.ofReal ((R⁻¹⁻¹ ^ 2) ^ 2)⁻¹ • spaceTimeMeasure l := by
  have hl' : 0 < l / ENNReal.ofReal R := ENNReal.div_pos hl.ne' ENNReal.ofReal_ne_top
  have h := (spaceTimeMaps _ hl').2.2 R⁻¹ (inv_pos.2 hR)
  rwa [div_ofReal_div_ofReal_inv hR] at h

/-- The image noise is a regular white noise. -/
theorem isRegularWhiteNoise_unit {l : ℝ≥0∞} (hl : 0 < l) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {R : ℝ} (hR : 0 < R) :
    IsRegularWhiteNoise (l / ENNReal.ofReal R) (unitNoiseOf R ξ) P := by
  obtain ⟨hS, hmap⟩ := unit_maps hl hR
  exact (mapNoise_isWhiteNoise l _ _ _ hS (pow_ne_zero 2 (inv_ne_zero hR.ne')) hmap Ω P ξ
    hξ.toIsWhiteNoise).2.1 hξ

/-- `ξ` is the image of `unitNoiseOf R ξ` under the inverse change of units. -/
theorem mapNoise_unitNoiseOf {l : ℝ≥0∞} (hl : 0 < l) {Ω : Type*} (ξ : NoiseSpace l → Ω → ℝ)
    {R : ℝ} (hR : 0 < R) :
    mapNoise (l' := l) (spaceTimeUnitChange R⁻¹) (R⁻¹⁻¹ ^ 2) (unitNoiseOf R ξ) = ξ := by
  obtain ⟨hS, hmap⟩ := unit_maps hl hR
  obtain ⟨hS', hmap'⟩ := unit_maps_inv hl hR
  funext g ω
  simp only [mapNoise, unitNoiseOf]
  congr 1
  refine WeightAux.noisePullback_eq_of_ae hS hmap _ g _ (WeightAux.pullback_ae hS' hmap' g)
    (Filter.Eventually.of_forall fun p => ?_)
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  have hp : spaceTimeUnitChange R⁻¹ (spaceTimeUnitChange R p) = p := by
    obtain ⟨r, z⟩ := p
    simp only [spaceTimeUnitChange, inv_inv, smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
      inv_pow]
    congr 1
    field_simp
  simp only [hp, inv_inv, ← mul_assoc, inv_pow, inv_mul_cancel₀ h2, one_mul]

/-- The noise of `ξ` before the time `R² t` is a function of the image noise before `t`. -/
theorem noiseSigma_le_unit {l : ℝ≥0∞} (hl : 0 < l) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    noiseSigma ξ (Iic (R ^ 2 * t) ×ˢ univ) ≤ noiseSigma (unitNoiseOf R ξ) (Iic t ×ˢ univ) := by
  obtain ⟨hS, hmap⟩ := unit_maps hl hR
  obtain ⟨hS', hmap'⟩ := unit_maps_inv hl hR
  have hw := (mapNoise_isWhiteNoise l _ _ _ hS (pow_ne_zero 2 (inv_ne_zero hR.ne')) hmap Ω P ξ
    hξ).1
  have h3 := (mapNoise_isWhiteNoise _ l _ _ hS' (pow_ne_zero 2 (inv_ne_zero (inv_ne_zero
    hR.ne'))) hmap' Ω P (unitNoiseOf R ξ) hw).2.2 (Iic (R ^ 2 * t) ×ˢ univ)
  rw [mapNoise_unitNoiseOf hl ξ hR] at h3
  refine h3.trans_eq ?_
  congr 1
  ext ⟨r, z⟩
  simp only [spaceTimeUnitChange, mem_preimage, mem_prod, mem_Iic, mem_univ, and_true, inv_pow,
    div_inv_eq_mul]
  rw [mul_comm r, mul_le_mul_iff_of_pos_left (pow_pos hR 2)]

theorem center_dilateHeight {l : ℝ≥0∞} (hlt : l < ⊤) {R : ℝ} (hR : 0 < R) (h : Height) :
    center (l / ENNReal.ofReal R) (dilateHeight R h) = dilateHeight R (center l h) := by
  ext x
  simp only [center, ContinuousMap.sub_apply, ContinuousMap.const_apply, dilateHeight_apply]
  congr 1
  exact cellMean_dilate hlt hR h

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}

omit [IsProbabilityMeasure P] in
/-- The heights of a stationary solution are periodic at every time, almost surely. -/
theorem ae_isPeriodic (hH : IsStationarySolution η d v ξ P H) (t : ℝ) :
    ∀ᵐ ω ∂P, IsPeriodic l (H t ω) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-t)
  filter_upwards [(hH.solves n).periodic] with ω hω
  exact hω t (by linarith)

/-- **A stationary solution in the unit of length `R`.** -/
theorem isStationarySolution_unit (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {R : ℝ} (hR : 0 < R)
    (hH : IsStationarySolution η d v ξ P H) :
    IsStationarySolution η (d / R) v (unitNoiseOf R ξ) P
      (fun t ω => dilateHeight R (H (R ^ 2 * t) ω)) := by
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have h2 : 0 < R ^ 2 := pow_pos hR 2
  refine ⟨fun t => (measurable_dilateHeight R).comp (hH.measurable _), fun n => ?_, fun t => ?_,
    fun t => ?_, fun s t hst => ?_, ?_⟩
  · -- the equation from `-n`
    obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ) * R ^ 2)
    have hsr : -(m : ℝ) ≤ R ^ 2 * -(n : ℝ) := by nlinarith
    have hres := Foundations.WholeLine.solution_restrict_add (c := fun _ => 0) (hH.solves m) hsr
      (fun t _ => hH.measurable t) (ae_of_all _ fun ω t _ => by ext x; simp)
    have hu := isKPZSolution_unit hd hv hl hR hres
    rwa [mul_div_cancel_left₀ _ h2.ne'] at hu
  · -- the law
    have hmap : P.map (fun ω => center (l / ENNReal.ofReal R) (dilateHeight R (H (R ^ 2 * t) ω)))
        = (P.map fun ω => center l (H (R ^ 2 * t) ω)).map (dilateHeight R) := by
      rw [Measure.map_map (measurable_dilateHeight R)]
      · congr 1
        funext ω
        exact center_dilateHeight hlt hR _
      · exact (_root_.KPZ.Foundations.StationaryProof.measurable_center hl hlt).comp (hH.measurable _)
    rw [hmap]
    exact Foundations.stationaryUnits η d v l hd hv hdl hlt _ (hH.law _) R hR
  · -- the past
    obtain ⟨φ, hφ, hae⟩ := hH.past (R ^ 2 * t)
    refine ⟨dilateHeight R ∘ φ, (measurable_dilateHeight R).comp
      (hφ.mono (noiseSigma_le_unit hl hξ.toIsWhiteNoise hR t) le_rfl), ?_⟩
    filter_upwards [hae] with ω hω
    simp only [Function.comp_apply, center_dilateHeight hlt hR, hω]
  · -- the flow
    have hst' : R ^ 2 * s < R ^ 2 * t := mul_lt_mul_of_pos_left hst h2
    have hT := (Foundations.flowTransform η d v l hd hv hdl hlt Ω P ξ hξ (R ^ 2 * s) (R ^ 2 * t)
      hst'.le).2.2 R hR
    filter_upwards [hT, hH.flow _ _ hst', ae_isPeriodic hH (R ^ 2 * s)] with ω hT hf hp
    have e := hT _ hp
    rw [mul_div_cancel_left₀ _ h2.ne', mul_div_cancel_left₀ _ h2.ne'] at e
    change dilateHeight R (H (R ^ 2 * t) ω) = flow η (d / R) v (unitNoiseOf R ξ) s t
      (dilateHeight R (H (R ^ 2 * s) ω)) ω
    rw [hf]
    exact e.symm
  · -- the normalisation
    filter_upwards [hH.normalised] with ω hω
    rw [mul_zero]
    exact (cellMean_dilate hlt hR _).trans hω

end KPZ.SHF.TheoremAProof
