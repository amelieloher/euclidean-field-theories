module

public import KPZ.Statements.Sec10.Radii
public import KPZ.Proofs.Strong.Measurements.Integrals
import KPZ.Proofs.Strong.Measurements.Units
import KPZ.Proofs.Strong.Measurements.Cell
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance
import KPZ.Proofs.Closed.StationaryCovarianceContrast
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Sanity

/-!
# The variance and the noise at large radii, at each observation time

Paper 2, proof of Proposition 7.10 (`p.strong`, `paper-strong/sections/07-measurements.tex:595–619`),
the parts "The variance" and "The noise": by (e.measurements.formulas) `V_R ≍ κ_T(0)` and
`Q_R = T⁻¹ ∫ κ_T`, and Proposition 7.9 (`p.contrast`, Lean `StationaryCovarianceContrast`) bounds
`κ`. Here this is done for the mean conditional variances at every observation time `t ∈ [0,1]`
(upper bounds) and at `t = 1` (lower bounds), in units of the radius; the setting (exit units,
side `l√T`, the dilated stationary law) is copied from the proof of Proposition 10.9 of the original paper
(`Proofs/Sec10/LargeRadii.lean`). The diffusivity `N_R` does not depend on the observation time and
is taken from `KPZ.largeStrongRadiusMeasurements`.
-/

open MeasureTheory Set KPZ.Foundations
open scoped ENNReal

namespace KPZ.Strong.MeasurementsProof

private noncomputable def dilateHeight (a : ℝ) (h : Height) : Height :=
  h.comp ⟨fun x => a • x, by fun_prop⟩

private theorem dilate_cancel {a : ℝ} (ha : 0 < a) (μ : Measure Height) :
    (μ.map (dilateHeight a⁻¹)).map (dilateHeight a) = μ := by
  have hm (b : ℝ) : Measurable (dilateHeight b) :=
    (ContinuousMap.continuous_precomp _).measurable
  rw [Measure.map_map (hm _) (hm _)]
  have he : dilateHeight a ∘ dilateHeight a⁻¹ = id := by
    funext h
    ext x
    change h (a⁻¹ • (a • x)) = h x
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  rw [he, Measure.map_id]

/-- The large-radius bounds for the mean conditional variances, at each observation time. -/
public theorem large_core (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ K a b T₀ : ℝ, 8 ≤ K ∧ 0 < a ∧ 0 ≤ b ∧ 2 ≤ T₀ ∧
    ∀ (l : ℝ≥0∞), l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
    ∀ (d v : ℝ), TwoSidedWindow Cw d v →
    ∀ T : ℝ, T₀ ≤ T → K * growthRadius η d v P ξ T ≤ l.toReal * Real.sqrt T →
    ∀ μ : Measure Height, IsStationaryLaw η (d / Real.sqrt T) v l μ →
      (∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧ ∀ t, 0 ≤ t →
        pointIntegral η (d / Real.sqrt T) v μ Pl ξl t = f t ∧
        cellIntegral η (d / Real.sqrt T) v μ Pl ξl t = g t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        pointIntegral η (d / Real.sqrt T) v μ Pl ξl t ∈
          Icc 0 (b * twoEndedGrowthSize η d v P ξ T ^ 2) ∧
        cellIntegral η (d / Real.sqrt T) v μ Pl ξl t ∈
          Icc 0 (b * twoEndedGrowthSize η d v P ξ T ^ 3)) ∧
      a * twoEndedGrowthSize η d v P ξ T ^ 2 ≤ pointIntegral η (d / Real.sqrt T) v μ Pl ξl 1 ∧
      a * twoEndedGrowthSize η d v P ξ T ^ 3 ≤ cellIntegral η (d / Real.sqrt T) v μ Pl ξl 1 := by
  obtain ⟨K₃, T₃, c₃, hK₃, hT₃, hc₃, hc₃small, contrast⟩ := stationaryCovarianceContrast η Cw hCw
  obtain ⟨B₃, hB₃, contrast⟩ := contrast 3 (by norm_num)
  let K := max 8 K₃
  let a := min c₃ (Real.pi * c₃ ^ 3)
  let b := max B₃ (B₃ * LargeRadiiProof.decayMass)
  have hK : 8 ≤ K := le_max_left _ _
  refine ⟨K, a, b, T₃, hK, lt_min hc₃ (by positivity), hB₃.le.trans (le_max_left _ _), hT₃, ?_⟩
  intro l hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw T hT₀ hperiod μ hμ
  let A := twoEndedGrowthSize η d v P ξ T
  let r := growthRadius η d v P ξ T
  let σ := Real.sqrt T
  change (∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧ ∀ t, 0 ≤ t →
        pointIntegral η (d / σ) v μ Pl ξl t = f t ∧ cellIntegral η (d / σ) v μ Pl ξl t = g t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, pointIntegral η (d / σ) v μ Pl ξl t ∈ Icc 0 (b * A ^ 2) ∧
        cellIntegral η (d / σ) v μ Pl ξl t ∈ Icc 0 (b * A ^ 3)) ∧
      a * A ^ 2 ≤ pointIntegral η (d / σ) v μ Pl ξl 1 ∧
      a * A ^ 3 ≤ cellIntegral η (d / σ) v μ Pl ξl 1
  have hT : 2 ≤ T := hT₃.trans hT₀
  have hTpos : 0 < T := by linarith only [hT]
  have hσ : 0 < σ := Real.sqrt_pos.2 hTpos
  have hσsq : σ ^ 2 = T := Real.sq_sqrt hTpos.le
  have hσone : 1 ≤ σ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith only [hT])
  have hAone : 1 ≤ A := one_le_twoEndedGrowthSize η v P d ξ T
  have hA : 0 < A := zero_lt_one.trans_le hAone
  have hrsq : r ^ 2 = T * A := Real.sq_sqrt (mul_nonneg hTpos.le hA.le)
  have hσr : σ ≤ r := Real.sqrt_le_sqrt (le_mul_of_one_le_right hTpos.le hAone)
  have hr : 0 < r := hσ.trans_le hσr
  have hL : 8 ≤ l.toReal := by
    have hh := (mul_le_mul hK hσr hσ.le ((by norm_num : (0 : ℝ) ≤ 8).trans hK)).trans hperiod
    exact le_of_mul_le_mul_right hh hσ
  have hlPos : 0 < l.toReal := by linarith only [hL]
  have hlOne : 1 ≤ l := by
    rw [← ENNReal.ofReal_toReal hlt.ne]
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ l.toReal by linarith only [hL])
  let le' := l * ENNReal.ofReal σ
  have hleFin : le' < ⊤ := ENNReal.mul_lt_top hlt ENNReal.ofReal_lt_top
  have hleReal : le'.toReal = l.toReal * σ := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hσ.le]
  have hle8real : 8 ≤ le'.toReal := by
    rw [hleReal]
    exact hL.trans (le_mul_of_one_le_right hlPos.le hσone)
  have hle8 : 8 ≤ le' := by
    rw [← ENNReal.ofReal_toReal hleFin.ne]
    simpa using ENNReal.ofReal_le_ofReal hle8real
  have hlePos : 0 < le' := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le hle8
  have hde : ENNReal.ofReal d ≤ le' := by
    rw [← ENNReal.ofReal_toReal hleFin.ne]
    exact ENNReal.ofReal_le_ofReal (hw.d_le_one.trans (by linarith only [hle8real]))
  have hdσ : d / σ ≤ 1 :=
    (div_le_iff₀ hσ).mpr (by simpa only [one_mul] using hw.d_le_one.trans hσone)
  have hde' : ENNReal.ofReal (d / σ) ≤ l :=
    (ENNReal.ofReal_le_ofReal hdσ).trans (by simpa using hlOne)
  have hperiod' : K * r ≤ le'.toReal := by rwa [hleReal]
  have hper₃ : K₃ * r ≤ le'.toReal :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le).trans hperiod'
  let ν := μ.map (dilateHeight σ⁻¹)
  have hsideBack : l / ENNReal.ofReal σ⁻¹ = le' := by
    rw [ENNReal.ofReal_inv_of_pos hσ, div_eq_mul_inv, inv_inv]
  have hside : l = le' / ENNReal.ofReal σ := by
    symm
    exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hσ).ne' ENNReal.ofReal_ne_top
  have hν : IsStationaryLaw η d v le' ν := by
    have hh := stationaryUnits η (d / σ) v l (div_pos hw.d_pos hσ)
      hw.v_pos.le hde' hlt μ hμ σ⁻¹ (inv_pos.mpr hσ)
    rw [hsideBack, div_inv_eq_mul, div_mul_cancel₀ _ hσ.ne'] at hh
    exact hh
  obtain ⟨Ωe, mΩe, Pe, ξe, hPe, hξe⟩ := StationaryProof.exists_regular le' hlePos
  let := mΩe
  let := hPe
  let := hν.1
  let κ (t : ℝ) (z : Plane) := stationaryMeanCovariance η d v ν Pe ξe (T * t) T 0 z
  have hμeq : ν.map (dilateHeight σ) = μ := dilate_cancel hσ μ
  have hX (t : ℝ) (ht : 0 ≤ t) : pointIntegral η (d / σ) v μ Pl ξl t = κ t 0 := by
    have h := point_integral_units hw.d_pos hw.v_pos.le hde hleFin hξe hξl hν hTpos hside ht
    change pointIntegral η (d / σ) v (ν.map (dilateHeight σ)) Pl ξl t = _ at h
    rwa [hμeq] at h
  have hY (t : ℝ) (ht : 0 ≤ t) :
      cellIntegral η (d / σ) v μ Pl ξl t = T⁻¹ * ∫ z in cell le', κ t z := by
    have h := cell_integral_units hw.d_pos hw.v_pos.le hde hleFin hξe hξl hν hTpos hside ht
    change (∫ h, condVariance η (d / σ) v Pl ξl t (fun h => cellMean l (smoothedHeight 1 h)) h
      ∂(ν.map (dilateHeight σ))) = _ at h
    rw [hμeq] at h
    unfold cellIntegral
    rw [h, hleReal, ← mul_assoc, mul_pow, hσsq]
    congr 1
    field_simp
  have hκjoint := MeasurementReduction.measurable_stationary_covariance (η := η) hw.d_pos
    hw.v_pos.le hde hξe ν T
  have hj : Measurable (fun p : ℝ × Plane => (T * p.1, (0 : Plane), p.2)) :=
    (measurable_const.mul measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  have hκt' := hκjoint.comp hj
  have hκt : Measurable (Function.uncurry κ) := hκt'
  have hκm (t : ℝ) : Measurable (κ t) := hκt.of_uncurry_left
  have hcdata := contrast le' hle8 hleFin Ω P ξ hξ Ωe Pe ξe hξe d v hw ν hν
    T (by linarith only [hT]) (by simpa only [max_eq_left hT] using hper₃)
  simp only [max_eq_left hT] at hcdata
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : Plane) :
      0 ≤ κ t z ∧ κ t z ≤ B₃ * A ^ 2 * (1 + torusNorm le' z / r) ^ (-(3 : ℝ)) :=
    ((hcdata.1 (T * t) ⟨mul_nonneg hTpos.le ht.1,
      mul_le_of_le_one_right hTpos.le ht.2⟩).2 z).2
  have hupper (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    cell_upper hlePos hleFin hr (by positivity) (hκm t) (hu t ht)
  have hlow (z : Plane) (hz : ‖z‖ ≤ c₃ * r) : c₃ * A ^ 2 ≤ κ 1 z := by
    simpa only [κ, mul_one] using hcdata.2.2 hT₀ z hz
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfit : 2 * (c₃ * r) ≤ le'.toReal := by
    calc
      _ = (2 * c₃) * r := by ring
      _ ≤ K * r := mul_le_mul_of_nonneg_right (by linarith only [hc₃small, hK]) hr.le
      _ ≤ _ := hperiod'
  have hcellLow := cell_lower hlePos hleFin hr hc₃ hfit (hupper 1 h1).2.1
    (fun z => (hu 1 h1 z).1) hlow
  have hgm : Measurable (fun t => T⁻¹ * ∫ z in cell le', κ t z) := by
    have h := hκt.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cell le'))
    exact h.measurable.const_mul _
  refine ⟨⟨fun t => κ t 0, fun t => T⁻¹ * ∫ z in cell le', κ t z,
    hκt.of_uncurry_right, hgm,
    fun t ht => ⟨hX t ht, hY t ht⟩⟩, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨h0, h0'⟩, -, hc, hc'⟩ := hupper t ht
    rw [hX t ht.1, hY t ht.1]
    have hb0 : B₃ * A ^ 2 ≤ b * A ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    refine ⟨⟨h0, h0'.trans hb0⟩, mul_nonneg (inv_nonneg.mpr hTpos.le) hc, ?_⟩
    rw [inv_mul_le_iff₀ hTpos]
    calc
      _ ≤ B₃ * A ^ 2 * (r ^ 2 * LargeRadiiProof.decayMass) := hc'
      _ = T * ((B₃ * LargeRadiiProof.decayMass) * A ^ 3) := by rw [hrsq]; ring
      _ ≤ T * (b * A ^ 3) := by
        gcongr
        exact le_max_right _ _
  · rw [hX 1 zero_le_one]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hlow 0 (by simpa using (mul_pos hc₃ hr).le))
  · rw [hY 1 zero_le_one, le_inv_mul_iff₀ hTpos]
    calc
      T * (a * A ^ 3) ≤ T * (Real.pi * c₃ ^ 3 * A ^ 3) := by
        gcongr
        exact min_le_right _ _
      _ = Real.pi * (c₃ * r) ^ 2 * (c₃ * A ^ 2) := by rw [mul_pow, hrsq]; ring
      _ ≤ _ := hcellLow

end KPZ.Strong.MeasurementsProof
