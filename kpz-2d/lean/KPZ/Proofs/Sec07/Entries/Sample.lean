module

public import KPZ.Proofs.Sec07.Entries.Ratio
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Sec05.Energy.Stationary
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Foundations.MeasurementIntegrals
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Integral.Pi
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Products of matrix height tests are integrals of the sampled positions.
Bounded tests and periodic heights ensure the required probabilistic integrability. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.MatrixEntryProof

@[expose] def heightTest (f : Plane → ℝ) (H : Height) : ℝ :=
  ∫ x, f x ∂maximiser 1 H 0

private def density (z : Height × Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel 1 (0 - z.2) * Real.exp (z.1 z.2 - smoothedHeight 1 z.1 0))

private theorem density_measurable : Measurable density := by
  have hF : Measurable (fun z : Height × Plane => smoothedHeight 1 z.1 0) :=
    Foundations.maximiserMeasurable.1.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_const)
  unfold density heatKernel
  exact Measurable.ennreal_ofReal ((by fun_prop : Measurable (fun z : Height × Plane =>
      (2 * Real.pi * 1)⁻¹ * Real.exp (-‖(0 : Plane) - z.2‖ ^ 2 / (2 * 1)))).mul
    ((continuous_eval.measurable.sub hF).exp))

private theorem heightTest_density (f : Plane → ℝ) (H : Height) :
    heightTest f H = ∫ x, (density (H, x)).toReal * f x := by
  change (∫ x, f x ∂volume.withDensity (density ∘ Prod.mk H)) = _
  exact integral_withDensity_eq_integral_toReal_smul (g := f)
    (density_measurable.comp measurable_prodMk_left) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)

theorem heightTest_measurable {f : Plane → ℝ} (hf : Measurable f) :
    Measurable (heightTest f) := by
  change Measurable (fun H => heightTest f H)
  simp_rw [heightTest_density]
  exact ((density_measurable.ennreal_toReal.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure Plane))).measurable

theorem heightTest_bound {f : Plane → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {H : Height} (hH : IsPeriodic l H) :
    |heightTest f H| ≤ M := by
  obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H) hH
  let : IsProbabilityMeasure (maximiser 1 H 0) :=
    Foundations.HeightHeat.maximiser_probability one_pos H.continuous.measurable
      (fun x => (le_abs_self _).trans (hB x)) 0
  rw [heightTest, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact hf x)).trans_eq (by rw [probReal_univ, mul_one])

theorem heightTest_add_const (f : Plane → ℝ) {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {H : Height} (hH : IsPeriodic l H) (c : ℝ) :
    heightTest f (H + ContinuousMap.const Plane c) = heightTest f H := by
  unfold heightTest
  rw [Energy.maximiser_add_const hl hlt one_pos hH]

theorem matrix_height_test (η : Mollifier) (ψ : MatrixBump) (U d : ℝ) (l : ℝ≥0∞)
    (r : Option (Fin 2)) (H : Height) (hU : U ≠ 0) :
    U * heightTest (matrixTest η ψ U d l r) H =
      match r with
      | none => radialHeightTest ψ l H
      | some i => directionalHeightTest η ψ d l i H := by
  cases r <;> simp only [matrixTest, matrixNumerator, testRatio, heightTest,
    radialHeightTest, directionalHeightTest, normalizedHeightTest, integral_div,
    mul_div_cancel₀ _ hU]

private theorem periodize_parity (l : ℝ≥0∞) {f : Plane → ℝ} {e : ℝ}
    (hf : ∀ x, f (-x) = e * f x) (x : Plane) :
    periodize l f (-x) = e * periodize l f x := by
  let p : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      invFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      left_inv := fun β => Subtype.ext (neg_neg β.1)
      right_inv := fun β => Subtype.ext (neg_neg β.1) }
  unfold periodize
  rw [← p.tsum_eq (fun β : lattice l => f (-x - β)), ← tsum_mul_left]
  apply tsum_congr fun β => ?_
  change f (-x - -β.1) = e * f (x - β.1)
  rw [show -x - -β.1 = -(x - β.1) by abel, hf]

private theorem heat_even (x : Plane) : heatKernel 1 (-x) = heatKernel 1 x := by
  simp only [heatKernel, norm_neg]

theorem matrix_test_odd (η : Mollifier) (ψ : MatrixBump) (U : ℝ)
    {d : ℝ} (hd : 0 < d) (l : ℝ≥0∞) (i : Fin 2) (x : Plane) :
    matrixTest η ψ U d l (some i) (-x) = -matrixTest η ψ U d l (some i) x := by
  simp only [matrixTest, matrixNumerator, testRatio]
  rw [periodize_parity l (fun y => (directional_odd η ψ hd i y).trans (neg_one_mul _).symm),
    periodize_parity l (fun y => (heat_even y).trans (one_mul _).symm), one_mul, neg_one_mul,
    neg_div, neg_div]

private theorem heightTest_reflection {f : Plane → ℝ} (hf : ∀ x, f (-x) = -f x)
    (H : Height) :
    heightTest f (H.comp ⟨Neg.neg, continuous_neg⟩) = -heightTest f H := by
  let H' := H.comp ⟨Neg.neg, continuous_neg⟩
  have hm := Measure.measurePreserving_neg (volume : Measure Plane)
  have he : smoothedHeight 1 H' 0 = smoothedHeight 1 H 0 := by
    unfold smoothedHeight
    congr 1
    have hh := hm.integral_comp (Homeomorph.neg Plane).measurableEmbedding
      (fun x => heatKernel 1 (0 - x) * Real.exp (H x))
    simpa only [H', ContinuousMap.comp_apply, ContinuousMap.coe_mk, zero_sub, neg_neg,
      heat_even] using hh
  rw [heightTest_density, heightTest_density]
  have hh := hm.integral_comp (Homeomorph.neg Plane).measurableEmbedding
    (fun x => (density (H, x)).toReal * f x)
  have hh' : (∫ x, (density (H', x)).toReal * f x) =
      -(∫ x, (density (H, -x)).toReal * f (-x)) := by
    rw [← integral_neg]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [hf]
    simp only [density, he, H', ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      zero_sub, neg_neg, heat_even, mul_neg, neg_neg]
  rw [hh', hh]

theorem stationary_test_mean_zero {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {μ : Measure Height} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hμ : IsStationaryLaw η d v l μ) {f : Plane → ℝ} (hf : Measurable f)
    (hodd : ∀ x, f (-x) = -f x) :
    ∫ h, heightTest f h ∂μ = 0 := by
  let e : Plane ≃ᵃⁱ[ℝ] Plane := (LinearIsometryEquiv.neg ℝ (E := Plane)).toAffineIsometryEquiv
  have hmap := (Foundations.stationaryInvariance η d v l hd hv hdl hlt μ hμ).2 e
    (fun x y => by
      change x - y ∈ lattice l ↔ -x - -y ∈ lattice l
      rw [show -x - -y = -(x - y) by abel]
      exact ⟨WeightAux.neg_mem_lattice, fun h => by simpa only [neg_neg] using WeightAux.neg_mem_lattice h⟩)
  have hm : Measurable (fun h : Height => h.comp ⟨e, e.continuous⟩) :=
    (ContinuousMap.continuous_precomp _).measurable
  have he := integral_map hm.aemeasurable (heightTest_measurable hf).aestronglyMeasurable
    (μ := μ)
  rw [hmap] at he
  have hh (H : Height) : heightTest f (H.comp ⟨e, e.continuous⟩) = -heightTest f H :=
    heightTest_reflection hodd H
  simp only [hh, integral_neg] at he
  linarith

theorem time_law {τ : ℝ} (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    IsProbabilityMeasure (scaledObservationTimeLaw τ) ∧
    ∀ᵐ T ∂scaledObservationTimeLaw τ, T ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hP, hs, _, _, _⟩ := Foundations.observationTimeLawFacts
  let := hP
  have hm : Measurable (fun t : ℝ => τ * t) := measurable_const.mul measurable_id
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hP, ?_⟩
  change Icc 0 1 ∈ ae (Measure.map (fun t => τ * t) observationTimeLaw)
  rw [mem_ae_map_iff hm.aemeasurable measurableSet_Icc]
  filter_upwards [ae_iff.mpr hs] with t ht
  exact ⟨mul_nonneg hτ ht.1, (mul_le_of_le_one_right hτ ht.2).trans hτ₁⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

@[expose] def pairMoment (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (V W : Height → ℝ) (t : ℝ) : ℝ :=
  ∫ z : Height × Ω, V z.1 * W (flow η d v ξ 0 t z.1 z.2) ∂μ.prod P

omit [IsProbabilityMeasure P] in
private theorem clamped_flow_measurable (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P) :
    Measurable (fun z : ℝ × (Height × Ω) => flow η d v ξ 0 (max z.1 0) z.2.1 z.2.2) :=
  (Foundations.flowWeak_measurable_clamped_flow η hd hv hdl hξ.measurable_uncurry 0).comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

theorem pairMoment_ae_measurable {m : Measure ℝ} (hm : ∀ᵐ t ∂m, 0 ≤ t)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P)
    {V W : Height → ℝ} (hV : Measurable V) (hW : Measurable W) [IsFiniteMeasure μ] :
    AEStronglyMeasurable (pairMoment η d v μ P ξ V W) m := by
  have he := (hV.comp measurable_snd.fst).mul (hW.comp (clamped_flow_measurable (η := η) hd hv hdl hξ))
  refine (he.stronglyMeasurable.integral_prod_right' (ν := μ.prod P)).aestronglyMeasurable.congr ?_
  filter_upwards [hm] with t ht
  simp only [pairMoment, Pi.mul_apply, Function.comp_apply, max_eq_left ht]

private theorem pair_ae_bound (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {t : ℝ} (ht : 0 ≤ t) {V W : Height → ℝ} (hV : Measurable V) (hW : Measurable W)
    {B C : ℝ} (hB : 0 ≤ B)
    (hVB : ∀ h : Height, IsPeriodic l h → |V h| ≤ B) (hWC : ∀ h : Height, IsPeriodic l h → |W h| ≤ C) :
    ∀ᵐ z : Height × Ω ∂μ.prod P, ‖V z.1 * W (flow η d v ξ 0 t z.1 z.2)‖ ≤ B * C := by
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨hF, _, hper, _⟩ := Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht
  rw [Measure.ae_prod_iff_ae_ae]
  · filter_upwards [hμ.2.1] with h hh
    filter_upwards [hper] with ω hω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hVB h hh.1) (hWC _ (hω _ hh.1).1) (abs_nonneg _) hB
  · exact measurableSet_le (((hV.comp measurable_fst).mul (hW.comp hF)).norm) measurable_const

private theorem pair_integrable (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {t : ℝ} (ht : 0 ≤ t) {V W : Height → ℝ} (hV : Measurable V) (hW : Measurable W)
    {B C : ℝ} (hB : 0 ≤ B)
    (hVB : ∀ h : Height, IsPeriodic l h → |V h| ≤ B)
    (hWC : ∀ h : Height, IsPeriodic l h → |W h| ≤ C) :
    Integrable (fun z : Height × Ω => V z.1 * W (flow η d v ξ 0 t z.1 z.2)) (μ.prod P) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hF := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).1
  exact (integrable_const (B * C)).mono' ((hV.comp measurable_fst).mul
    (hW.comp hF)).aestronglyMeasurable (pair_ae_bound hd hv hdl hlt hξ hμ ht hV hW hB hVB hWC)

/-- All shapes in Lemma 6.12 use only the short initial and the first future group. -/
theorem observation_pair (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {t : ℝ} (ht : 0 ≤ t) (a : ObservationShape)
    (ha : ∀ i, a.group i = 1 ∨ a.group i = 2)
    (ha₁ : a.firstPower = 0) (ha₂ : a.secondPower = 0)
    (f : Fin a.positions → Plane → ℝ) {V W : Height → ℝ}
    (hV : Measurable V) (hW : Measurable W)
    (hprod : ∀ h h' : Height,
      (∏ i, heightTest (f i) (if a.group i = 1 then h else h')) = V h * W h') :
    (∫ z, observationSampleIntegral η d v ξ t a
      (fun X => ∏ i, f i (X i)) z ∂observationInputLaw μ P) =
        pairMoment η d v μ P ξ V W t := by
  let : IsProbabilityMeasure μ := hμ.1
  let π := fun z : Height × (Ω × Ω) => (z.1, z.2.1)
  have hp : MeasurePreserving π (observationInputLaw μ P) (μ.prod P) :=
    (MeasurePreserving.id μ).prod (measurePreserving_fst (μ := P) (ν := P))
  have hF := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).1
  have hm := integral_map hp.measurable.aemeasurable
    (((hV.comp measurable_fst).mul (hW.comp hF)).aestronglyMeasurable
      (μ := (observationInputLaw μ P).map π))
  simp only [hp.map_eq, Pi.mul_apply, Function.comp_apply, π] at hm
  unfold pairMoment
  rw [hm]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  have hpos (i : Fin a.positions) :
      observationMaximiser η d v ξ t z (a.group i) =
        maximiser 1 (if a.group i = 1 then z.1 else flow η d v ξ 0 t z.1 z.2.1) 0 := by
    rcases ha i with hi | hi <;> simp [hi, observationMaximiser]
  let : ∀ i : Fin a.positions,
      SigmaFinite (observationMaximiser η d v ξ t z (a.group i)) := fun i => by
    rw [hpos, maximiser]
    infer_instance
  rw [observationSampleIntegral, ha₁, ha₂, pow_zero, pow_zero, one_mul, one_mul,
    integral_fintype_prod_eq_prod, ← hprod]
  apply Finset.prod_congr rfl fun i _ => ?_
  rw [hpos]
  by_cases hi : a.group i = 1 <;> simp only [hi, ite_true, ite_false, heightTest]

theorem pairMoment_one [SFinite μ] (V : Height → ℝ) (t : ℝ) :
    pairMoment η d v μ P ξ V (fun _ => 1) t = ∫ h, V h ∂μ := by
  unfold pairMoment
  rw [integral_prod_mul V (fun _ : Ω => (1 : ℝ))]
  simp only [integral_const, probReal_univ, one_smul, mul_one]

theorem energy_difference {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v) (hl : 1 ≤ l) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {V W : Height → ℝ} (hV : Measurable V) (hW : Measurable W)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hVB : ∀ h : Height, IsPeriodic l h → |V h| ≤ B)
    (hWC : ∀ h : Height, IsPeriodic l h → |W h| ≤ C)
    (hconst : ∀ h : Height, IsPeriodic l h → ∀ c : ℝ,
      V (h + ContinuousMap.const Plane c) = V h) :
    energyPairing η d v τ μ P ξ V W =
      2 * ((∫ h, W h * V h ∂μ) -
        ∫ t, pairMoment η d v μ P ξ W V t ∂scaledObservationTimeLaw τ) := by
  obtain ⟨hP, hs⟩ := time_law hτ.le hτ₁
  let := hP
  let m := scaledObservationTimeLaw τ
  let : IsProbabilityMeasure μ := hμ.1
  have he (t : ℝ) (ht : 0 ≤ t) :
      (∫ h, ∫ ω, W h * (V h - V (flow η d v ξ 0 t h ω)) ∂P ∂μ) =
        (∫ h, W h * V h ∂μ) - pairMoment η d v μ P ξ W V t := by
    have h₁ := pair_integrable hd.1 hv.le hdl hlt hξ hμ ht (hW.mul hV) measurable_const
      (mul_nonneg hC hB) (fun h hp => by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hWC h hp) (hVB h hp) (abs_nonneg _) hC)
      (W := fun _ => (1 : ℝ)) (fun _ _ => le_of_eq abs_one)
    have h₂ := pair_integrable hd.1 hv.le hdl hlt hξ hμ ht hW hV hC hWC hVB
    have heq : (fun z : Height × Ω => W z.1 * (V z.1 - V (flow η d v ξ 0 t z.1 z.2))) =
        (fun z : Height × Ω => W z.1 * V z.1 * 1) -
          (fun z : Height × Ω => W z.1 * V (flow η d v ξ 0 t z.1 z.2)) := by
      funext z
      simp only [Pi.sub_apply, mul_one, mul_sub]
    have hprod := integral_prod _ ((h₁.sub h₂).congr (ae_of_all _ fun z => (congrFun heq z).symm))
    rw [← hprod, heq]
    change (∫ z, (W * V) z.1 * 1 - W z.1 * V (flow η d v ξ 0 t z.1 z.2) ∂μ.prod P) = _
    rw [integral_sub h₁ h₂]
    exact congrArg (· - pairMoment η d v μ P ξ W V t)
      (pairMoment_one (η := η) (ξ := ξ) (d := d) (v := v) (μ := μ) (P := P) (W * V) t)
  have hjoint := ((Foundations.stationaryMeasurementIntegrals η Ω P l ξ hξ hl hlt
    d hd v hv μ hμ).2.2 τ ⟨hτ, hτ₁⟩ V W hV hW
    ⟨max B C, fun h hp => ⟨(hVB h hp).trans (le_max_left ..),
      (hWC h hp).trans (le_max_right ..)⟩⟩ hconst).1
  have ht := hjoint.integral_prod_left
  have hdiff : Integrable (fun t => (∫ h, W h * V h ∂μ) - pairMoment η d v μ P ξ W V t) m :=
    ht.congr (by
      filter_upwards [hs, hjoint.prod_right_ae] with t ht hti
      rw [← he t ht.1]
      exact integral_prod _ hti)
  have hi : Integrable (pairMoment η d v μ P ξ W V) m :=
    ((integrable_const (∫ h, W h * V h ∂μ)).sub hdiff).congr
      (ae_of_all _ fun t => sub_sub_cancel _ (pairMoment η d v μ P ξ W V t))
  unfold energyPairing
  congr 1
  calc
    _ = ∫ t, (∫ h, W h * V h ∂μ) - pairMoment η d v μ P ξ W V t ∂m :=
      integral_congr_ae (hs.mono fun t ht => he t ht.1)
    _ = _ := by rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]

end KPZ.MatrixEntryProof
