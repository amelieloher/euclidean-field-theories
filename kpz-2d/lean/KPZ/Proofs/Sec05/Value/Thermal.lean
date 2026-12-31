module

public import KPZ.Proofs.Sec05.Value.Stationary
import KPZ.Proofs.Sec05.Value.Heat
import KPZ.Proofs.Sec05.Value.Spatial
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.MomentKernels.Potential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiating the expected smoothed height

The heat equation in Section 5.1 and spatial stationarity give the
positive-time derivative used in Corollary 5.3.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Laplacian

namespace KPZ.ValueProof

open Foundations

public theorem integrable_exp_osc (hM : StationaryMoments.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun h : Height => Real.exp (p * osc h)) μ := by
  obtain ⟨C, hC⟩ := hM η d l hd hdl hlt 0 p v hp
  have h := (hC v hv le_rfl μ hμ).2
  have hm := (Tools.measurable_osc.const_mul p).exp
  have he : (∫⁻ h : Height, ENNReal.ofReal (Real.exp (p * osc h)) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono fun _ => le_add_right le_rfl).trans h)
  exact (integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable he).congr
    (Eventually.of_forall fun h => ENNReal.toReal_ofReal (Real.exp_pos (p * osc h)).le)

private noncomputable def smoothedMap (s : ℝ) (l : ℝ≥0∞) (hl : 0 < l) (hlt : l < ⊤)
    (hs : 0 < s) : Height → Height :=
  Function.extend (Subtype.val : {h : Height // IsPeriodic l h} → Height)
    (fun h => ⟨smoothedHeight s h.1, ((smoothedHeightCalculus h.1
      (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h.1) h.2) s hs).2.1).continuous⟩) 0

private theorem measurable_smoothedMap {s : ℝ} {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (hs : 0 < s) :
    Measurable (smoothedMap s l hl hlt hs) := by
  apply (MeasurableEmbedding.subtype_coe (Tools.measurableSet_isPeriodic l)).measurable_extend
  · apply ContinuousMap.measurable_iff_eval.2
    intro x
    change Measurable ((fun p : (ℝ × Height) × Plane => smoothedHeight p.1.1 p.1.2 p.2) ∘
      fun h : {h : Height // IsPeriodic l h} => ((s, h.1), x))
    exact maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_subtype_coe).prodMk measurable_const)
  · exact measurable_zero

private theorem smoothedMap_apply {s : ℝ} {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (hs : 0 < s)
    {h : Height} (hh : IsPeriodic l h) :
    (smoothedMap s l hl hlt hs h : Plane → ℝ) = smoothedHeight s h := by
  let g (u : {h : Height // IsPeriodic l h}) : Height :=
    ⟨smoothedHeight s u.1, ((smoothedHeightCalculus u.1
      (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := u.1) u.2) s hs).2.1).continuous⟩
  let u : {h : Height // IsPeriodic l h} := ⟨h,hh⟩
  have he : Function.extend Subtype.val g (0 : Height → Height) u.val = g u :=
    Subtype.val_injective.extend_apply g (0 : Height → Height) u
  exact congrArg (fun v : Height => (v : Plane → ℝ)) he

private theorem translation_periodic {l : ℝ≥0∞} {h : Height} (hh : IsPeriodic l h) (x : Plane) :
    IsPeriodic l (translateHeight x h) := by
  intro b hb y
  simp only [translateHeight_apply]
  rw [add_right_comm, hh b hb]

private theorem smoothed_translate (s : ℝ) (h : Height) (x y : Plane) :
    smoothedHeight s (translateHeight x h) y = smoothedHeight s h (y + x) := by
  unfold smoothedHeight
  simp only [translateHeight_apply]
  congr 1
  let f (z : Plane) := heatKernel s (y + x - z) * Real.exp (h z)
  have he (z : Plane) : y + x - (z + x) = y - z := by abel
  simpa only [f, he] using integral_add_right_eq_self f x

private theorem smoothedMap_covariance {s : ℝ} {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (hs : 0 < s)
    {h : Height} (hh : IsPeriodic l h) (x : Plane) :
    smoothedMap s l hl hlt hs (translateHeight x h) =
      translateHeight x (smoothedMap s l hl hlt hs h) := by
  ext y
  rw [translateHeight_apply]
  calc
    _ = smoothedHeight s (translateHeight x h) y :=
      congrFun (smoothedMap_apply hl hlt hs (translation_periodic hh x)) y
    _ = smoothedHeight s h (y+x) := smoothed_translate s h x y
    _ = _ := (congrFun (smoothedMap_apply hl hlt hs hh) (y+x)).symm

private theorem osc_controls_height {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {h : Height}
    (hh : IsPeriodic l h ∧ cellMean l h = 0) : ∀ x, |h x| ≤ osc h := by
  intro x
  simpa only [center_eq hh.2] using Tools.abs_center_le_osc hl hlt hh.1 x

/-- At every positive smoothing time the gradient is square integrable and gives twice the derivative. -/
public theorem expectedHeight_derivative (hI : StationaryInvariance.Stmt)
    (hM : StationaryMoments.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun h : Height => ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2) μ ∧
    HasDerivAt (expectedHeight μ)
      ((∫ h : Height, ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2 ∂μ) / 2) s := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let U := smoothedMap s l hl hlt hs
  have hU : Measurable U := measurable_smoothedMap hl hlt hs
  have hUs : ∀ᵐ h ∂μ, ContDiff ℝ (⊤ : ℕ∞) (U h : Plane → ℝ) ∧ IsPeriodic l (U h) := by
    filter_upwards [hμ.2.1] with h hh
    rw [show (U h : Plane → ℝ) = smoothedHeight s h from smoothedMap_apply hl hlt hs hh.1]
    have hC := osc_controls_height hl hlt hh
    have hc := smoothedHeightCalculus h ⟨_,hC⟩ s hs
    exact ⟨hc.2.1, hc.2.2.1 l hh.1⟩
  let D (t : ℝ) (h : Height) :=
    (Δ (smoothedHeight t h) 0 + ‖fderiv ℝ (smoothedHeight t h) 0‖ ^ 2) / 2
  let G (h : Height) := gradientSq (U h,0)
  let L (h : Height) := heightLaplacian (U h,0)
  have hGm : Measurable G := measurable_gradientSq.comp (hU.prodMk measurable_const)
  have hLm : Measurable L := measurable_heightLaplacian.comp (hU.prodMk measurable_const)
  have hGbound : ∀ᵐ h ∂μ, ∀ x, ‖gradientSq (U h,x)‖ ≤ (9 / s) * Real.exp (4 * osc h) := by
    filter_upwards [hμ.2.1] with h hh x
    have hb := (smoothed_jet_bounds hs (osc_controls_height hl hlt hh) x).1
    have hu : (U h : Plane → ℝ) = smoothedHeight s h := smoothedMap_apply hl hlt hs hh.1
    simp only [gradientSq, Real.norm_of_nonneg (sq_nonneg _), hu]
    refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hs.le, mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring_nf
  have hGint := (integrable_exp_osc hM hd hv hdl hlt hμ (by norm_num : (1 : ℝ) ≤ 4)).const_mul (9 / s)
  have hG : Integrable G μ := hGint.mono' hGm.aestronglyMeasurable (hGbound.mono fun h hh => hh 0)
  let M (h : Height) := (1 + Real.exp (2 * osc h)) / s
  have hM' : Integrable M μ :=
    ((integrable_const (1 : ℝ)).add (integrable_exp_osc hM hd hv hdl hlt hμ (by norm_num : (1 : ℝ) ≤ 2))).div_const s
  have hLbound : ∀ᵐ h ∂μ, ∀ x, ‖heightLaplacian (U h,x)‖ ≤ 2 * M h + (9 / s) * Real.exp (4 * osc h) := by
    filter_upwards [hμ.2.1, hUs, hGbound] with h hh hu hg x
    have he : (U h : Plane → ℝ) = smoothedHeight s h := smoothedMap_apply hl hlt hs hh.1
    have hb := (smoothed_jet_bounds hs (osc_controls_height hl hlt hh) x).2
    have hsum : ‖Δ (smoothedHeight s h) x + ‖fderiv ℝ (smoothedHeight s h) x‖ ^ 2‖ ≤ 2 * M h := by
      rwa [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by norm_num), mul_comm] at hb
    have hgx := hg x
    simp only [gradientSq, he, Real.norm_of_nonneg (sq_nonneg _)] at hgx
    rw [heightLaplacian_eq hu.1, he]
    calc
      _ = ‖(Δ (smoothedHeight s h) x + ‖fderiv ℝ (smoothedHeight s h) x‖ ^ 2) -
        ‖fderiv ℝ (smoothedHeight s h) x‖ ^ 2‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hsum (by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hgx))
  obtain ⟨hL, hLzero⟩ := expected_laplacian_zero hl hlt hU hUs ((hM'.const_mul 2).add hGint)
    hLbound (translateHeight_law hI hd hv hdl hlt hμ) (fun x =>
      hμ.2.1.mono fun h hh => smoothedMap_covariance hl hlt hs hh.1 x)
  have hDeq : D s =ᵐ[μ] fun h => ((L + G) h) / 2 := by
    filter_upwards [hμ.2.1, hUs] with h hh hu
    have he : (U h : Plane → ℝ) = smoothedHeight s h := smoothedMap_apply hl hlt hs hh.1
    simp only [D, Pi.add_apply, L, G, gradientSq, heightLaplacian_eq hu.1, he]
  have hDmeas := (((hLm.add hGm).div_const 2).aestronglyMeasurable (μ := μ)).congr hDeq.symm
  have hm (r : ℝ) : Measurable (fun h : Height => smoothedHeight r h 0) := by
    change Measurable ((fun p : (ℝ × Height) × Plane => smoothedHeight p.1.1 p.1.2 p.2) ∘
      fun h => ((r,h),0))
    exact maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r (h : Height) => smoothedHeight r h 0) (F' := D) (s := Ioi (s / 2))
    (bound := fun h => M h * 2)
    (Ioi_mem_nhds (by linarith only [hs]))
    (Eventually.of_forall fun r => (hm r).aestronglyMeasurable)
    (integrable_smoothed hl hlt hμ.2.1 (integrable_osc hM hd hv hdl hlt hμ) hs)
    hDmeas (hμ.2.1.mono fun h hh r hr => ?_) (hM'.mul_const 2)
    (hμ.2.1.mono fun h hh r hr =>
      (smoothedHeightCalculus h ⟨_,osc_controls_height hl hlt hh⟩ r
        (lt_trans (by positivity) hr)).2.2.2.2.1 0)).2
  · have hGeq : G =ᵐ[μ] fun h : Height => ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2 := by
      filter_upwards [hμ.2.1] with h hh
      simp only [G, gradientSq, show (U h : Plane → ℝ) = smoothedHeight s h from
        smoothedMap_apply hl hlt hs hh.1]
    refine ⟨hG.congr hGeq, hderiv.congr_deriv ?_⟩
    rw [integral_congr_ae hDeq, integral_div, integral_add' hL hG, hLzero, zero_add, integral_congr_ae hGeq]
  · have hr' : 0 < r := lt_trans (by positivity) hr
    refine (smoothed_jet_bounds hr' (osc_controls_height hl hlt hh) 0).2.trans ?_
    dsimp only [M]
    calc
      _ ≤ (1 + Real.exp (2 * osc h)) / (s / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hr.le
      _ = _ := by ring

/-- The expected energy with its continuous value at zero. -/
@[expose] public noncomputable def closedEnergy (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (μ : Measure Height) (s : ℝ) : ℝ :=
  if 0 < s then expectedEnergy η d v l μ s else pairPotential η d v 0

private theorem torusPotential_at_zero {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) :
    torusPotential η d v l 0 = pairPotential η d v 0 := by
  have hdL : d ≤ l.toReal := by
    rwa [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hdl
  apply ContactSquare.periodize_eq_of_short_support (R := d / 4)
  · intro y hy
    have hh : 1 / 4 < ‖d⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← div_eq_inv_mul, lt_div_iff₀ hd]
      linarith only [hy]
    simp only [pairPotential, rescale, η.autocorr_eq_zero_of_lt hh, mul_zero]
  · simp only [norm_zero, zero_add]
    linarith only [hd, hdL]

public theorem closedEnergy_continuousOn {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) :
    ContinuousOn (closedEnergy η d v l μ) (Ici 0) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let W := torusPotential η d v l
  let w := pairPotential η d v 0
  have hW : Continuous W := moments_continuous_periodized_pairPotential (v := v) η hd hl
  have hw (z : Plane) : 0 ≤ W z ∧ W z ≤ w :=
    moments_periodized_pairPotential_bounds η hd hv hl hdl z
  have hW0 : W 0 = w := torusPotential_at_zero hd hdl hlt
  have hw₀ : 0 ≤ w := hW0 ▸ (hw 0).1
  let F (s : ℝ) (h : Height) := if 0 < s then energy η d v l s h else w
  have hFm (s : ℝ) : Measurable (F s) := by
    by_cases hs : 0 < s
    · simp only [F, ite_eq_left hs]
      change Measurable ((fun p : ℝ × Height => energy η d v l p.1 p.2) ∘ fun h => (s,h))
      exact (measurable_energy hd hl).comp (measurable_const.prodMk measurable_id)
    · simpa only [F, ite_eq_right hs] using (measurable_const : Measurable (fun _ : Height => w))
  have hF (s : ℝ) : (∫ h, F s h ∂μ) = closedEnergy η d v l μ s := by
    by_cases hs : 0 < s <;> simp only [hs, F, closedEnergy, ite_true, ite_false, expectedEnergy,
      energy, integral_const, probReal_univ, one_smul, w]
  rw [← funext hF]
  intro s hs
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => w)
  · exact Eventually.of_forall fun r => (hFm r).aestronglyMeasurable
  · exact Eventually.of_forall fun r => hμ.2.1.mono fun h hh => by
      by_cases hr : 0 < r
      · obtain ⟨hn, hu⟩ := energy_bounds (η := η) hd hv hdl hlt hr hh.1
        simpa only [F, ite_eq_left hr, Real.norm_of_nonneg hn] using hu
      · simp only [F, ite_eq_right hr, Real.norm_of_nonneg hw₀, le_refl]
  · exact integrable_const _
  · filter_upwards [hμ.2.1] with h hh
    obtain ⟨E, hE, hE0, he⟩ := pairing_continuous_extension h
      (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh.1) W hW
      (fun z => (abs_of_nonneg (hw z).1).trans_le (hw z).2)
    have hEq (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) : E r = F r h := by
      by_cases hp : 0 < r
      · simpa only [F, ite_eq_left hp, energy, pairing, W] using he r hp
      · have : r = 0 := le_antisymm (le_of_not_gt hp) hr
        subst r
        simp only [F, lt_irrefl, ite_false, hE0, hW0]
    rw [← hEq s hs]
    exact (hE.continuousWithinAt : ContinuousWithinAt E (Ici 0) s).congr'
      (eventually_nhdsWithin_of_forall (fun r hr => hEq r hr))

public theorem closedEnergy_nonneg {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (s : ℝ) :
    0 ≤ closedEnergy η d v l μ s := by
  by_cases hs : 0 < s
  · rw [closedEnergy, ite_eq_left hs]
    apply integral_nonneg_of_ae
    filter_upwards [hμ.2.1] with h hh
    exact (energy_bounds (η := η) hd hv hdl hlt hs hh.1).1
  · rw [closedEnergy, ite_eq_right hs]
    exact (moments_periodized_pairPotential_bounds η hd hv ((ENNReal.ofReal_pos.mpr hd).trans_le hdl)
      hdl 0).1.trans (moments_periodized_pairPotential_bounds η hd hv
        ((ENNReal.ofReal_pos.mpr hd).trans_le hdl) hdl 0).2

end KPZ.ValueProof
