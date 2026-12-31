module

public import KPZ.Statements.Sec10.MeasurementReduction
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Common.CellDilation

/-!
# The single-time measurement integrals in other units (paper 2, Section 7.6)

Paper 2 (`paper-strong/sections/07-measurements.tex`, (e.measurements.formulas)) reads the variance
and the noise measurement at radius `R` as the mean covariance `κ_T` of the smoothed heights,
`T = R²`. The theorem `KPZ.Foundations.strongMeasurementsInUnits` (original paper, (10.20)) does this for the
measurements averaged over the observation-time law β. Here the same change of units is done at
each fixed observation time `t ≥ 0` (in units of `R`), which is what the single-time measurements of
paper 2, Definition 1.2 (observation time `R²`, i.e. `t = 1`) need.

The private lemmas below are copied from `Proofs/Sec10/MeasurementReduction/StrongUnits.lean`
(they are private there); only the two final identities are new.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Strong.MeasurementsProof

open KPZ.Foundations KPZ.Foundations.MeasurementReduction

private noncomputable def dilate (a : ℝ) (h : Height) : Height :=
  h.comp ⟨fun x => a • x, by fun_prop⟩

private theorem measurable_dilate (a : ℝ) : Measurable (dilate a) :=
  (ContinuousMap.continuous_precomp _).measurable

private theorem smoothed_dilate {a : ℝ} (ha : 0 < a) (h : Height) (x : Plane) :
    smoothedHeight 1 (dilate a h) x = smoothedHeight (a ^ 2) h (a • x) := by
  let g (z : Plane) := heatKernel (a ^ 2) (a • x - z) * Real.exp (h z)
  have he (z : Plane) : heatKernel 1 (x - z) * Real.exp (dilate a h z) = a ^ 2 * g (a • z) := by
    have hk : heatKernel 1 (x - z) = a ^ 2 * heatKernel (a ^ 2) (a • (x - z)) := by
      unfold heatKernel
      rw [norm_smul, Real.norm_of_nonneg ha.le]
      have harg : -(a * ‖x - z‖) ^ 2 / (2 * a ^ 2) = -‖x - z‖ ^ 2 / (2 * 1) := by
        field_simp [ha.ne']
      rw [harg, ← mul_assoc]
      congr 1
      field_simp [ha.ne', Real.pi_ne_zero]
    rw [hk, smul_sub]
    change (_ * _) * Real.exp (h (a • z)) = _ * (_ * Real.exp (h (a • z)))
    rw [mul_assoc]
  unfold smoothedHeight
  rw [funext he]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g a (hR := ha.le),
    finrank_euclideanSpace_fin, smul_eq_mul]
  congr 1
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

private theorem period_dilate {l : ℝ≥0∞} {a : ℝ} (ha : 0 < a) {h : Height}
    (hh : IsPeriodic l h) : IsPeriodic (l / ENNReal.ofReal a) (dilate a h) := by
  intro β hβ x
  have he : a • β ∈ lattice l := by
    obtain ⟨k, rfl⟩ := hβ
    refine ⟨k, ?_⟩
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, smul_smul]
    field_simp
  change h (a • (x + β)) = h (a • x)
  rw [smul_add, hh _ he]

private theorem measurable_cell_readout (l : ℝ≥0∞) (b : ℝ) :
    Measurable (fun h : Height => cellMean l (smoothedHeight b h)) := by
  unfold cellMean
  let V := (volume : Measure Plane).restrict (cell l)
  have hm := (measurable_smooth_readout b).stronglyMeasurable.integral_prod_right' (ν := V)
  exact hm.measurable.const_mul _

private theorem measurable_cond_variance {η : Mollifier} {l : ℝ≥0∞} {d v t : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) (ht : 0 ≤ t) {Φ : Height → ℝ} (hΦ : Measurable Φ) :
    Measurable (condVariance η d v P ξ t Φ) := by
  let F (p : Height × Ω) := Φ (flow η d v ξ 0 t p.1 p.2)
  have hF : Measurable F := hΦ.comp (StationaryProof.measurable_flow (η := η) hd hv hdl hξ ht)
  let m (h : Height) := ∫ ω, F (h, ω) ∂P
  have hm : Measurable m := (hF.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have he (h : Height) : condVariance η d v P ξ t Φ h = ∫ ω, (F (h, ω) - m h) ^ 2 ∂P := by
    have hh : Measurable (fun ω => F (h, ω)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    exact variance_eq_integral hh.aemeasurable
  rw [funext he]
  exact (((hF.sub (hm.comp measurable_fst)).pow_const 2).stronglyMeasurable.integral_prod_right'
    (ν := P)).measurable

private theorem variance_dilate {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : NoiseSpace l → Ω → ℝ} {a : ℝ} (ha : 0 < a)
    {ξ' : NoiseSpace (l / ENNReal.ofReal a) → Ω' → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsRegularWhiteNoise _ ξ' P')
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) {t : ℝ} (ht : 0 ≤ t)
    {Φ : Height → ℝ} (hΦ : Measurable Φ) :
    (∫ h, condVariance η (d / a) v P' ξ' t Φ h ∂μ.map (dilate a)) =
      ∫ h, condVariance η d v P ξ (a ^ 2 * t) (Φ ∘ dilate a) h ∂μ := by
  let l' := l / ENNReal.ofReal a
  let d' := d / a
  have ha₀ : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hlt' : l' < ⊤ := ENNReal.div_lt_top hlt.ne ha₀
  have hd' : 0 < d' := div_pos hd ha
  have hdl' : ENNReal.ofReal d' ≤ l' := by
    change ENNReal.ofReal (d / a) ≤ l / ENNReal.ofReal a
    rw [ENNReal.ofReal_div_of_pos ha]
    exact ENNReal.div_le_div_right hdl _
  have ht₀ : 0 ≤ a ^ 2 * t := mul_nonneg (sq_nonneg _) ht
  have ⟨hmS, hmap⟩ := (spaceTimeMaps l hl).2.2 a ha
  let ζ : NoiseSpace l' → Ω → ℝ := mapNoise (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
  have hζ : IsRegularWhiteNoise l' ζ P :=
    (mapNoise_isWhiteNoise l l' _ _ hmS (pow_ne_zero _ (inv_ne_zero ha.ne')) hmap
      Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  have htr := (flowTransform η d v l hd hv hdl hlt Ω P ξ hξ 0 (a ^ 2 * t) ht₀).2.2 a ha
  have hscale : a ^ 2 * t / a ^ 2 = t := by field_simp [ha.ne']
  rw [zero_div, hscale] at htr
  have hcond := measurable_cond_variance (η := η) hd' hv hdl' hξ' ht hΦ
  rw [integral_map (measurable_dilate a).aemeasurable hcond.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hμ.2.1] with h hh
  let h' := dilate a h
  have hper : IsPeriodic l' h' := period_dilate ha hh.1
  let U' := flow η d' v ξ' 0 t h'
  let Uζ := flow η d' v ζ 0 t h'
  have hU' : Measurable U' :=
    StationaryProof.measurable_random_flow (η := η) hd' hv hdl' hξ' ht measurable_const
  have hUζ : Measurable Uζ :=
    StationaryProof.measurable_random_flow (η := η) hd' hv hdl' hζ ht measurable_const
  have hnoise : P'.map U' = P.map Uζ :=
    fixed_flow_law (η := η) hd' hv hdl' hlt' hξ' hζ ht hper
  change Var[Φ ∘ U'; P'] = Var[(Φ ∘ dilate a) ∘ flow η d v ξ 0 (a ^ 2 * t) h; P]
  rw [← variance_map hΦ.aemeasurable hU'.aemeasurable, hnoise,
    variance_map hΦ.aemeasurable hUζ.aemeasurable]
  apply variance_congr
  filter_upwards [htr] with ω hω
  exact congrArg Φ (hω h hh.1)

variable {η : Mollifier} {l l' : ℝ≥0∞} {d v T : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ}
  {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {ξ' : NoiseSpace l' → Ω' → ℝ}

/-- The point integral at one observation time, in units of `R`: with `a = √T`, the mean
conditional variance of `F_1(H_t, 0)` for the dilated law equals the mean covariance
`κ(T t, T; 0, 0)` in the original units. -/
public theorem point_integral_units (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsRegularWhiteNoise l' ξ' P')
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (hT : 0 < T)
    (hside : l' = l / ENNReal.ofReal (Real.sqrt T)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ h, condVariance η (d / Real.sqrt T) v P' ξ' t (fun h => smoothedHeight 1 h 0) h
        ∂(μ.map (fun h : Height => h.comp ⟨fun x => Real.sqrt T • x, by fun_prop⟩))) =
      stationaryMeanCovariance η d v μ P ξ (T * t) T 0 0 := by
  subst hside
  let a := Real.sqrt T
  have ha : 0 < a := Real.sqrt_pos.mpr hT
  have haT : a ^ 2 = T := Real.sq_sqrt hT.le
  let Φ₀ (h : Height) := smoothedHeight 1 h 0
  let Ψ₀ (h : Height) := smoothedHeight T h 0
  have hΦ₀ : Measurable Φ₀ := maximiserMeasurable.1.comp
    (show Measurable (fun h : Height => ((1, h), (0 : Plane))) from
      (measurable_const.prodMk measurable_id).prodMk measurable_const)
  have he₀ : Φ₀ ∘ dilate a = Ψ₀ := by
    funext h
    change smoothedHeight 1 (dilate a h) 0 = smoothedHeight T h 0
    rw [smoothed_dilate ha, haT, smul_zero]
  change (∫ h, condVariance η (d / a) v P' ξ' t Φ₀ h ∂μ.map (dilate a)) = _
  rw [variance_dilate ha hd hv hdl hlt hξ hξ' hμ ht hΦ₀, he₀, haT]
  apply integral_congr_ae
  refine ae_of_all _ fun h => ?_
  have ht' : 0 ≤ T * t := mul_nonneg hT.le ht
  have hm := StationaryProof.measurable_random_flow (η := η) hd hv hdl hξ ht'
    (measurable_const (a := h))
  have hΨ₀ : Measurable Ψ₀ := maximiserMeasurable.1.comp
    (show Measurable (fun h : Height => ((T, h), (0 : Plane))) from
      (measurable_const.prodMk measurable_id).prodMk measurable_const)
  exact (covariance_self (hΨ₀.comp hm).aemeasurable).symm

/-- The cell integral at one observation time, in units of `R`: with `a = √T`, the mean
conditional variance of the torus average of `F_1(H_t, ·)` for the dilated law equals `l⁻²` times
the integral of `κ(T t, T; 0, ·)` over the cell of side `l`, in the original units. -/
public theorem cell_integral_units (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsRegularWhiteNoise l' ξ' P')
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (hT : 0 < T)
    (hside : l' = l / ENNReal.ofReal (Real.sqrt T)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ h, condVariance η (d / Real.sqrt T) v P' ξ' t (fun h => cellMean l' (smoothedHeight 1 h)) h
        ∂(μ.map (fun h : Height => h.comp ⟨fun x => Real.sqrt T • x, by fun_prop⟩))) =
      (l.toReal ^ 2)⁻¹ * ∫ z in cell l, stationaryMeanCovariance η d v μ P ξ (T * t) T 0 z := by
  subst hside
  let a := Real.sqrt T
  have ha : 0 < a := Real.sqrt_pos.mpr hT
  have haT : a ^ 2 = T := Real.sq_sqrt hT.le
  let l' := l / ENNReal.ofReal a
  let Φ (h : Height) := cellMean l' (smoothedHeight 1 h)
  let Ψ (h : Height) := cellMean l (smoothedHeight T h)
  have hΦ : Measurable Φ := measurable_cell_readout l' 1
  have he : Φ ∘ dilate a = Ψ := by
    funext h
    change cellMean l' (smoothedHeight 1 (dilate a h)) = cellMean l (smoothedHeight T h)
    have hfun : smoothedHeight 1 (dilate a h) = fun x => smoothedHeight T h (a • x) := by
      funext x
      rw [smoothed_dilate ha, haT]
    rw [hfun]
    exact KPZ.cellMean_dilate hlt ha (smoothedHeight T h)
  change (∫ h, condVariance η (d / a) v P' ξ' t Φ h ∂μ.map (dilate a)) = _
  rw [variance_dilate ha hd hv hdl hlt hξ hξ' hμ ht hΦ, he, haT]
  exact (stationaryMeanCellVariance η l hlt Ω P ξ hξ d v hd hv hdl μ hμ
    (T * t) T (mul_nonneg hT.le ht) hT).2.2.2

end KPZ.Strong.MeasurementsProof
