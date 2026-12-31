module

public import KPZ.Proofs.Sec07.Linear.FiniteStart
import KPZ.Proofs.Sec07.Linear.NoiseCancellation
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Foundations.Flow.Weak.MildDrift
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
public import KPZ.Proofs.Foundations.HeatDuhamel.Source
import KPZ.Proofs.Foundations.HeatDuhamel.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Centering the initial term and the drift in the finite-start mild equation of
Step 2 of the proof of Lemma 7.1. -/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.LinearExpansion

open Foundations

private theorem heatAverage_sub_const {s : ℝ} (hs : 0 < s) {f : Plane → ℝ}
    (hm : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (a : ℝ) (x : Plane) :
    HeightHeat.heatAverage s (fun y => f y - a) x = heatFlow s f x - a := by
  rw [heatFlow_change_variables hs]
  simp only [HeightHeat.heatAverage, mul_sub]
  rw [integral_sub (HeightHeat.heatAverage_integrable hm hB hs x)
    ((HeightHeat.kernel_integrable hs x).mul_const a), integral_mul_const,
    HeightHeat.kernel_mass hs x, one_mul]

private theorem gradient_norm_eq (f : Plane → ℝ) (x : Plane) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
  (InnerProductSpace.toDual ℝ Plane).symm.norm_map _

private theorem gradient_sub_const (f : Plane → ℝ) (a : ℝ) (x : Plane) :
    gradient (fun y => f y - a) x = gradient f x := by
  simp only [gradient, fderiv_sub_const]

private theorem gradient_add_const (f : Plane → ℝ) (a : ℝ) (x : Plane) :
    gradient (fun y => f y + a) x = gradient f x := by
  simpa only [sub_neg_eq_add] using gradient_sub_const f (-a) x

private theorem integrable_average_drift {F : ℝ → Height} (hF : Measurable F)
    {r t w : ℝ} {B : ℝ → ℝ} (hB : IntegrableOn B (Icc r t))
    (h : ∀ᵐ q ∂volume.restrict (Icc r t), ∀ z, ‖gradient (F q) z‖ ^ 2 ≤ B q)
    (x : Plane) :
    IntegrableOn (fun q => HeightHeat.heatAverage (t-q)
      (fun z => ‖gradient (F q) z‖ ^ 2 - w) x) (Icc r t) := by
  have hm : Measurable (fun z : ℝ × Plane =>
      ‖gradient (F z.1) z.2‖ ^ 2 - w) :=
    (((HeatDuhamel.measurable_height_gradient.comp
      ((hF.comp measurable_fst).prodMk measurable_snd)).norm).pow_const 2).sub_const w
  have hk : Measurable (fun z : ℝ × Plane => heatKernel (t-z.1) (x-z.2)) := by
    unfold heatKernel
    fun_prop
  have hM : IntegrableOn (fun q => B q + |w|) (Icc r t) :=
    hB.add (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  refine hM.mono' (hk.mul hm).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  have htime : ∀ᵐ q ∂volume.restrict (Icc r t), q < t := by
    rw [Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume) (a := r) (b := t)).symm]
    exact (ae_restrict_mem measurableSet_Ico).mono fun _ hq => hq.2
  filter_upwards [htime, h] with q hq hqB
  have hbound (z : Plane) : |‖gradient (F q) z‖ ^ 2 - w| ≤ B q + |w| := by
    calc
      _ ≤ |‖gradient (F q) z‖ ^ 2| + |w| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (‖gradient (F q) z‖ ^ 2) (-w)
      _ ≤ _ := by rw [abs_of_nonneg (sq_nonneg _)]; exact add_le_add (hqB z) le_rfl
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (HeightHeat.heatAverage_bounds (sub_pos.mpr hq)
    (hm.comp measurable_prodMk_left) (fun z => (abs_le.mp (hbound z)).1)
    (fun z => (abs_le.mp (hbound z)).2) x)

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}

theorem finite_centered_difference (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 ≤ v)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hH : IsStationarySolution η d v ξ P H)
    {V : ℝ → Ω → Height} (hVm : Measurable (Function.uncurry V))
    (hV : ∀ u, ∀ᵐ ω ∂P, V u ω = center l (H u ω))
    {s r t : ℝ} (hsr : s < r) (hrt : r < t) (x y : Plane)
    (hi : ∀ z, ∀ᵐ ω ∂P, IntegrableOn (fun q =>
      HeatDuhamel.source l (t-q) (V q ω) (V q ω) z) (Iio t)) :
    let L := stationaryHeatHeight η d 1 ξ
    let D := fun q ω z => V q ω z - Real.sqrt v * L q ω z
    let R := fun ω z => heatFlow (t-r) (V r ω) z - Real.sqrt v * heatFlow (t-r) (L r ω) z
    let F := fun ω z => ∫ q in Ioo r t, HeatDuhamel.source l (t-q) (V q ω) (V q ω) z
    ∀ᵐ ω ∂P, D t ω x - D t ω y = R ω x - R ω y + (F ω x - F ω y) / 2 := by
  intro L D R F
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd₁).trans hl
  let h (ω : Ω) := center l (H s ω)
  let U (q : ℝ) (ω : Ω) := flow η d v ξ s q (h ω) ω
  let Uc (q : ℝ) (ω : Ω) := U (max q s) ω
  let w := pairPotential η d v 0
  have hhm : Measurable h := (StationaryProof.measurable_center hl₀ hlt).comp (hH.measurable s)
  have hhp := (StationaryProof.start_support hl₀ hlt (hH.law s) hhm rfl).mono fun _ h => h.1
  have hUc : Measurable (Function.uncurry Uc) :=
    (flowWeak_measurable_clamped_flow η hd hv hdl hξ.measurable_uncurry s).comp
      ((measurable_fst.prodMk (hhm.comp measurable_snd)).prodMk measurable_snd)
  let c (q : ℝ) (ω : Ω) := cellMean l (H q ω) - cellMean l (H s ω)
  have he (q : ℝ) (hq : s < q) :
      ∀ᵐ ω ∂P, U q ω = V q ω + ContinuousMap.const Plane (c q ω) := by
    filter_upwards [flow_from_centered_start hd hv hdl hlt hξ hH hq, hV q] with ω hU hVω
    change U q ω = _ at hU
    rw [hU, hVω]
    ext z
    change H q ω z + -cellMean l (H s ω) = H q ω z - cellMean l (H q ω) +
      (cellMean l (H q ω) - cellMean l (H s ω))
    ring
  have hpV := StationaryProof.start_support hl₀ hlt (hH.law r)
    ((StationaryProof.measurable_center hl₀ hlt).comp (hH.measurable r)) rfl
  let c' (q : ℝ) (ω : Ω) := Uc q ω 0 - V q ω 0
  have hc' : Measurable (Function.uncurry c') :=
    ((ContinuousMap.measurable_eval 0).comp hUc).sub
      ((ContinuousMap.measurable_eval 0).comp hVm)
  have hcC : Continuous (ContinuousMap.const Plane : ℝ → Height) := by fun_prop
  have hcm : Measurable (Function.uncurry fun q ω => V q ω + ContinuousMap.const Plane (c' q ω)) :=
    hVm.add (hcC.measurable.comp hc')
  obtain ⟨B, _, hB⟩ := flowMild_drift_bound η hd hv hdl hlt hξ flowSmoothing flowBasic
    (t := t) hsr hhm hhp
  have hreg : ∀ᵐ ω ∂P, ∀ᵐ q ∂volume.restrict (Icc r t),
      Uc q ω = V q ω + ContinuousMap.const Plane (c' q ω) := by
    have hs : MeasurableSet {z : ℝ × Ω | Uc z.1 z.2 =
        V z.1 z.2 + ContinuousMap.const Plane (c' z.1 z.2)} :=
      measurableSet_eq_fun hUc hcm
    refine (Measure.ae_ae_comm (μ := volume.restrict (Icc r t)) (ν := P) hs).mp ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    have hq' : ∀ ω, Uc q ω = U q ω := fun ω => congrArg (fun u => U u ω)
      (max_eq_left (hsr.le.trans hq.1))
    filter_upwards [he q (hsr.trans_le hq.1)] with ω heω
    have he' := (hq' ω).trans heω
    have hs : c' q ω = c q ω := by
      change Uc q ω 0 - V q ω 0 = c q ω
      rw [he']
      change V q ω 0 + c q ω - V q ω 0 = c q ω
      ring
    rw [hs, he']
  filter_upwards [finite_mild_common_noise hd hd₁ hv hl hlt hξ hH hsr hrt x y,
    he r hsr, he t (hsr.trans hrt), hpV, hV r, hB, hreg, hi x, hi y] with
    ω hf her het hp hVr hBω hregω hix hiy
  have hheat (z : Plane) : heatFlow (t-r) (U r ω) z =
      heatFlow (t-r) (V r ω) z + c r ω := by
    obtain ⟨K, hK⟩ := Tools.bounded_of_periodic hl₀ hlt (h := V r ω) (hVr ▸ hp.1)
    have hτ := sub_pos.mpr hrt
    rw [heatFlow_change_variables hτ, her]
    change HeightHeat.heatAverage (t-r) (fun a => V r ω a + c r ω) z = _
    rw [show (fun a => V r ω a + c r ω) = fun a => V r ω a - (-c r ω) from
      funext fun _ => (sub_neg_eq_add _ _).symm]
    rw [heatAverage_sub_const hτ (V r ω).continuous.measurable hK, sub_neg_eq_add]
  let G (q : ℝ) (z : Plane) := HeightHeat.heatAverage (t-q)
    (fun a => ‖gradient (Uc q ω) a‖ ^ 2 - w) z
  have htime := (ae_restrict_mem (μ := volume) measurableSet_Icc : ∀ᵐ q ∂volume.restrict (Icc r t), q ∈ Icc r t)
  have hGbound : ∀ᵐ q ∂volume.restrict (Icc r t), ∀ z, ‖gradient (Uc q ω) z‖ ^ 2 ≤ B (q,ω) := by
    filter_upwards [htime, hBω.2] with q hq h
    simpa only [Uc, max_eq_left (hsr.le.trans hq.1), gradient_norm_eq] using h.2.2
  have hGi (z : Plane) : IntegrableOn (fun q => G q z) (Ioo r t) :=
    (integrable_average_drift (hUc.comp measurable_prodMk_right) hBω.1 hGbound z).mono_set Ioo_subset_Icc_self
  have hG (z : Plane) : (∫ q in r..t, ∫ a, heatKernel (t-q) (z-a) *
      (‖fderiv ℝ (U q ω) a‖ ^ 2 - w)) = ∫ q in Ioo r t, G q z := by
    rw [intervalIntegral.integral_of_le hrt.le, ← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := r) (b := t))]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with q hq
    simp only [G, HeightHeat.heatAverage, Uc, max_eq_left (hsr.le.trans hq.1.le), gradient_norm_eq]
  have hsource : ∀ᵐ q ∂volume.restrict (Ioo r t),
      G q x - G q y = HeatDuhamel.source l (t-q) (V q ω) (V q ω) x -
        HeatDuhamel.source l (t-q) (V q ω) (V q ω) y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
      ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hregω,
      ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hGbound] with q hq hqeq hqB
    have hg (z : Plane) : gradient (Uc q ω) z = gradient (V q ω) z := by
      rw [hqeq]
      exact gradient_add_const (V q ω) (c' q ω) z
    have hm : Measurable (fun z => ‖gradient (V q ω) z‖ ^ 2) :=
      ((HeatDuhamel.measurable_height_gradient.comp (measurable_const.prodMk measurable_id)).norm).pow_const 2
    have hb (z : Plane) : |‖gradient (V q ω) z‖ ^ 2| ≤ B (q,ω) := by
      rw [abs_of_nonneg (sq_nonneg _), ← hg]
      exact hqB z
    simp only [G, hg, heatAverage_sub_const (sub_pos.mpr hq.2) hm hb,
      HeatDuhamel.source, real_inner_self_eq_norm_sq]
    ring
  have hI : (∫ q in Ioo r t, G q x) - (∫ q in Ioo r t, G q y) = F ω x - F ω y := by
    rw [← integral_sub (hGi x) (hGi y)]
    unfold F
    rw [← integral_sub (hix.mono_set Ioo_subset_Iio_self) (hiy.mono_set Ioo_subset_Iio_self)]
    exact integral_congr_ae hsource
  change U t ω x - Real.sqrt v * L t ω x - (U t ω y - Real.sqrt v * L t ω y) = _ at hf
  rw [hheat, hheat, hG x, hG y, hI, het] at hf
  change V t ω x - Real.sqrt v * L t ω x - (V t ω y - Real.sqrt v * L t ω y) = _
  dsimp only [R]
  change V t ω x + c t ω - Real.sqrt v * L t ω x -
      (V t ω y + c t ω - Real.sqrt v * L t ω y) = _ at hf
  linarith only [hf]

end KPZ.LinearExpansion
