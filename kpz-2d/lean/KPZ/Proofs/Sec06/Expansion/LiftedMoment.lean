module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec05.Value.Thermal
import KPZ.Proofs.Sec05.Value.Spatial
import KPZ.Proofs.Sec05.Value.Heat
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.MeanVelocityPartIdentity

/-! The averaged second moment of the lifted maximiser, Step 1 of the proof of Theorem 6.4. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Laplacian

namespace KPZ.Expansion

open Foundations ValueProof

private noncomputable def smoothedMap (s : ℝ) (l : ℝ≥0∞) (hl : 0 < l) (hlt : l < ⊤)
    (hs : 0 < s) : Height → Height :=
  Function.extend (Subtype.val : {h : Height // IsPeriodic l h} → Height)
    (fun h => ⟨smoothedHeight s h.1, ((smoothedHeightCalculus h.1
      (KPZ.Foundations.Tools.bounded_of_periodic hl hlt h.2) s hs).2.1).continuous⟩) 0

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
      (KPZ.Foundations.Tools.bounded_of_periodic hl hlt u.2) s hs).2.1).continuous⟩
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

/-- The expected second moment differs from the free second moment by the expected
squared gradient. The expected gradient is bounded by the energy. -/
public theorem liftedSecondMoment_le_energy
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun h : Height => ∫ y, ‖y‖ ^ 2 ∂maximiser s h 0) μ ∧
    (∫ h : Height, ∫ y, ‖y‖ ^ 2 ∂maximiser s h 0 ∂μ) ≤
      2 * s + s ^ 2 *
        ∫ h : Height, pairing η d v l (maximiser s h 0) (maximiser s h 0) ∂μ := by
  let hI := stationaryInvariance
  let hM := stationaryMoments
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
  obtain ⟨hG, _, _, hidentity, hsign⟩ :=
    meanVelocity_partIdentity η d v l hd hv hdl hlt μ hμ s hs
  have heq : (fun h : Height => ∫ y, ‖y‖ ^ 2 ∂maximiser s h 0) =ᵐ[μ]
      fun h => 2 * s + s ^ 2 *
        (heightLaplacian (U h,0) + ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2) := by
    filter_upwards [hμ.2.1, hUs] with h hh hu
    rw [heightLaplacian_eq hu.1, show (U h : Plane → ℝ) = smoothedHeight s h
      from smoothedMap_apply hl hlt hs hh.1]
    have hm := (smoothedHeightCalculus h ⟨_, osc_controls_height hl hlt hh⟩ s hs
      ).2.2.2.2.2.2.1 0
    simpa only [sub_zero] using hm.2
  let L (h : Height) := heightLaplacian (U h,0)
  let G (h : Height) := ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2
  have hi : Integrable (fun h => s ^ 2 * (L h + G h)) μ := (hL.add hG).const_mul _
  refine ⟨((integrable_const (2 * s)).add hi).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  change (∫ h, (fun _ : Height => 2 * s) h + (fun x => s ^ 2 * (L x + G x)) h ∂μ) ≤ _
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_add (show Integrable L μ from hL) (show Integrable G μ from hG)]
  rw [show (∫ h, L h ∂μ) = 0 from hLzero, zero_add]
  dsimp only [G]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [hidentity, hsign])
    (sq_nonneg s)) _

end KPZ.Expansion
