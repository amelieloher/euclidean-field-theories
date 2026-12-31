module

public import KPZ.Defs.SHF.Measurements
public import KPZ.Statements.Sec10.Defs.Covariance
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.MeasurementIntegrals.Moments
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Sec06.Covariance.Units
import KPZ.Proofs.Sec07.Ordered.ScaleLaw
import KPZ.Proofs.Common.Covariance

/-!
# The prelimit covariance in units of the radius

Source: `paper-shf/sections/05-coupling.tex:56` ("in units of `R` ... the measurements and the
covariance do not change") and `04-stationary.tex:6-10` (the change of unit, Lemma 2.1 of paper 1).

For the stationary law `μ₀` of `(d, v, l)` with a regular white noise `ξ` under `P`, and `a > 0`:
the covariance `prelimitCovariance` of the stationary law of `(d/a, v, l/a)` (any noise) at the
point `a⁻¹ y` and time `1` is the mean covariance `κ(a², a²; 0, y)` of `μ₀` in the original units
(`prelimitCovariance_units`).

The private lemmas `measurable_cond_variance`, `period_rescale` and the per-height variance identity
`condVariance_rescale` are copied (with `rescaleHeight` for the private `dilate`) from
`Proofs/Strong/Measurements/Units.lean`, where they are private.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

open KPZ.Foundations KPZ.Foundations.MeasurementReduction

private theorem period_rescale {l : ℝ≥0∞} {a : ℝ} (ha : 0 < a) {h : Height}
    (hh : IsPeriodic l h) : IsPeriodic (l / ENNReal.ofReal a) (rescaleHeight a h) := by
  intro β hβ x
  have he : a • β ∈ lattice l := by
    obtain ⟨k, rfl⟩ := hβ
    refine ⟨k, ?_⟩
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, smul_smul]
    field_simp
  change h (a • (x + β)) = h (a • x)
  rw [smul_add, hh _ he]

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

/-- The conditional variance after the change of length unit by `a`, at one periodic height. -/
private theorem condVariance_rescale {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : NoiseSpace l → Ω → ℝ} {a : ℝ} (ha : 0 < a)
    {ξ' : NoiseSpace (l / ENNReal.ofReal a) → Ω' → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsRegularWhiteNoise _ ξ' P') {t : ℝ} (ht : 0 ≤ t)
    {Φ : Height → ℝ} (hΦ : Measurable Φ) {h : Height} (hh : IsPeriodic l h) :
    condVariance η (d / a) v P' ξ' t Φ (rescaleHeight a h) =
      condVariance η d v P ξ (a ^ 2 * t) (Φ ∘ rescaleHeight a) h := by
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
  let h' := rescaleHeight a h
  have hper : IsPeriodic l' h' := period_rescale ha hh
  let U' := flow η d' v ξ' 0 t h'
  let Uζ := flow η d' v ζ 0 t h'
  have hU' : Measurable U' :=
    StationaryProof.measurable_random_flow (η := η) hd' hv hdl' hξ' ht measurable_const
  have hUζ : Measurable Uζ :=
    StationaryProof.measurable_random_flow (η := η) hd' hv hdl' hζ ht measurable_const
  have hnoise : P'.map U' = P.map Uζ :=
    fixed_flow_law (η := η) hd' hv hdl' hlt' hξ' hζ ht hper
  change Var[Φ ∘ U'; P'] = Var[(Φ ∘ rescaleHeight a) ∘ flow η d v ξ 0 (a ^ 2 * t) h; P]
  rw [← variance_map hΦ.aemeasurable hU'.aemeasurable, hnoise,
    variance_map hΦ.aemeasurable hUζ.aemeasurable]
  apply variance_congr
  filter_upwards [htr] with ω hω
  have he : flow η d' v ζ 0 t h' ω = rescaleHeight a (flow η d v ξ 0 (a ^ 2 * t) h ω) := by
    exact hω h hh
  exact congrArg Φ he

private theorem measurable_smoothed_at (b : ℝ) (y : Plane) :
    Measurable (fun h : Height => smoothedHeight b h y) :=
  (measurable_smooth_readout b).comp (f := fun h : Height => (h, y))
    (measurable_id.prodMk measurable_const)

/-- `F_1(h(a ·), a⁻¹ y) = F_{a²}(h, y)`. -/
private theorem smoothed_rescale_one {a : ℝ} (ha : 0 < a) (h : Height) (y : Plane) :
    smoothedHeight 1 (rescaleHeight a h) (a⁻¹ • y) = smoothedHeight (a ^ 2) h y := by
  have h1 := CovarianceExpansion.smooth_rescale ha (pow_pos ha 2) h (a⁻¹ • y)
  rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, div_self (pow_ne_zero 2 ha.ne')] at h1
  rw [h1]
  rfl

variable {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ}

/-- **The prelimit covariance in units of `a`**: for the stationary laws `μ₀` of `(d, v, l)` and
`μ` of `(d/a, v, l' = l/a)` and any regular white noises, `κ^{μ}_1(a⁻¹ y) = κ^{μ₀}(a², a²; 0, y)`. -/
public theorem prelimitCovariance_units (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {μ₀ : Measure Height}
    (hμ₀ : IsStationaryLaw η d v l μ₀) {a : ℝ} (ha : 0 < a) {l' : ℝ≥0∞}
    (hl' : l' = l / ENNReal.ofReal a) {μ : Measure Height} (hμ : IsStationaryLaw η (d / a) v l' μ)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ' : NoiseSpace l' → Ω' → ℝ} (hξ' : IsRegularWhiteNoise l' ξ' P') (y : Plane) :
    SHF.prelimitCovariance η (d / a) v μ P' ξ' 1 (a⁻¹ • y) =
      stationaryMeanCovariance η d v μ₀ P ξ (a ^ 2) (a ^ 2) 0 y := by
  subst hl'
  let := hμ₀.1
  have hS := OrderedProof.ordered_scale_stationary hd hv hdl hlt ha hμ₀ hμ
  have hd' : 0 < d / a := div_pos hd ha
  have hdl' : ENNReal.ofReal (d / a) ≤ l / ENNReal.ofReal a := by
    rw [ENNReal.ofReal_div_of_pos ha]
    exact ENNReal.div_le_div_right hdl _
  set Φp : Height → ℝ := fun h' => smoothedHeight 1 h' 0 + smoothedHeight 1 h' (a⁻¹ • y)
  set Φm : Height → ℝ := fun h' => smoothedHeight 1 h' 0 - smoothedHeight 1 h' (a⁻¹ • y)
  have hΦp : Measurable Φp :=
    (measurable_smoothed_at 1 0).add (measurable_smoothed_at 1 (a⁻¹ • y))
  have hΦm : Measurable Φm :=
    (measurable_smoothed_at 1 0).sub (measurable_smoothed_at 1 (a⁻¹ • y))
  have hint : Measurable fun h => (condVariance η (d / a) v P' ξ' 1 Φp h -
      condVariance η (d / a) v P' ξ' 1 Φm h) / 4 :=
    ((measurable_cond_variance hd' hv hdl' hξ' zero_le_one hΦp).sub
      (measurable_cond_variance hd' hv hdl' hξ' zero_le_one hΦm)).div_const 4
  unfold SHF.prelimitCovariance stationaryMeanCovariance
  rw [← hS.map_eq, integral_map (OrderedProof.ordered_rescale_measurable a).aemeasurable
    hint.aestronglyMeasurable]
  -- the fibres of the smoothed heights are square integrable
  obtain ⟨_, -, hV⟩ := MeasurementProof.point_moments (η := η) hd hv hdl hlt hξ hμ₀ (pow_pos ha 2) (sq_nonneg a)
  have h0 := memLp_two_fiber (hV (a ^ 2) ⟨sq_nonneg a, le_rfl⟩ 0).1
  have hy := memLp_two_fiber (hV (a ^ 2) ⟨sq_nonneg a, le_rfl⟩ y).1
  refine integral_congr_ae ?_
  filter_upwards [hμ₀.2.1, h0, hy] with h hh hh0 hhy
  rw [condVariance_rescale ha hd hv hdl hlt hξ hξ' zero_le_one hΦp hh.1,
    condVariance_rescale ha hd hv hdl hlt hξ hξ' zero_le_one hΦm hh.1, mul_one]
  have hp : Φp ∘ rescaleHeight a =
      fun h' : Height => smoothedHeight (a ^ 2) h' 0 + smoothedHeight (a ^ 2) h' y := by
    funext h'
    simp only [Φp, Function.comp_apply]
    rw [← smoothed_rescale_one ha h' 0, ← smoothed_rescale_one ha h' y, smul_zero]
  have hm : Φm ∘ rescaleHeight a =
      fun h' : Height => smoothedHeight (a ^ 2) h' 0 - smoothedHeight (a ^ 2) h' y := by
    funext h'
    simp only [Φm, Function.comp_apply]
    rw [← smoothed_rescale_one ha h' 0, ← smoothed_rescale_one ha h' y, smul_zero]
  rw [hp, hm]
  simp only [condVariance]
  rw [variance_fun_add hh0 hhy, variance_fun_sub hh0 hhy]
  ring

end KPZ.SHF.MeasurementsProof
