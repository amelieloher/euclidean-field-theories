module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Foundations.Value
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Sec08.MomentKernels.Potential
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Foundations.StationaryShift.Geometry

/-!
# Stationary value increments

The expectation in the proof of Corollary 5.3 is read under the product of the
initial-height law and the noise law.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.ValueProof

open Foundations

private theorem linear_higher {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (j : ℕ) : iteratedFDeriv ℝ (j + 2) L = 0 := by
    induction j with
    | zero =>
      ext y a
      rw [iteratedFDeriv_succ_apply_left]
      have h : iteratedFDeriv ℝ 1 L = fun _ =>
          (continuousMultilinearCurryFin1 ℝ E ℝ).symm L := by
        ext u v
        simp only [iteratedFDeriv_one_apply, L.fderiv, continuousMultilinearCurryFin1_symm_apply]
      rw [h, fderiv_fun_const]
      rfl
    | succ j ih =>
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, iteratedFDeriv_succ_eq_comp_left, ih]
      simp only [Pi.zero_def, fderiv_fun_const, Function.comp_def, LinearIsometryEquiv.map_zero]

private theorem linear_growth :
    ∃ C N : ℝ, ∀ j ≤ 3, ∀ y : Fin 1 → ℝ,
      ‖iteratedFDeriv ℝ j (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) y‖ ≤
        C * Real.exp (N * ‖y‖) := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  refine ⟨‖L‖ + 1, 1, fun j _ y => ?_⟩
  change ‖iteratedFDeriv ℝ j L y‖ ≤ _
  rw [one_mul]
  have hExp : 1 ≤ Real.exp ‖y‖ := Real.one_le_exp (norm_nonneg _)
  have hL : 0 ≤ ‖L‖ := norm_nonneg L
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm y).trans <| mul_le_mul (by linarith) (by linarith only [Real.add_one_le_exp ‖y‖]) (norm_nonneg _) (by positivity)
  | succ j =>
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_one, L.fderiv]
      exact le_mul_of_one_le_right (by positivity) hExp |>.trans' (by linarith)
    | succ j =>
      rw [show j + 1 + 1 = j + 2 by omega, linear_higher, Pi.zero_apply, norm_zero]
      positivity

/-- Linear test at one centre, giving the fixed-initial-height mean increment. -/
private theorem linear_value (hV : ValueDriftCentres.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {h : Height} (hh : IsPeriodic l h) {S T : ℝ} (hT : 0 ≤ T) (hTS : T < S) :
    let E (t : ℝ) (ω : Ω) :=
      let m := maximiser (S - t) (flow η d v ξ 0 t h ω) 0
      pairing η d v l m m
    Integrable (valueAlong η d v ξ S T h 0) P ∧
    ∫ ω, valueAlong η d v ξ S T h 0 ω ∂P =
      ∫ t in (0 : ℝ)..T, ∫ ω, -(E t ω) / 2 ∂P := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hL₂ (y : Fin 1 → ℝ) (a : Fin 2 → (Fin 1 → ℝ)) :
      iteratedFDeriv ℝ 2 L y a = 0 := by
    rw [linear_higher L 0]
    rfl
  have hL₁ (y : Fin 1 → ℝ) :
      fderiv ℝ (L : (Fin 1 → ℝ) → ℝ) y (Pi.single 0 1) = 1 := by
    simp [L, ContinuousLinearMap.fderiv]
  obtain ⟨hI, _, hE⟩ := hV η d v l hd hv hdl hlt Ω P ξ hξ h hh 1 (fun _ => 0) S T hT hTS
    L L.contDiff linear_growth
  refine ⟨hI, ?_⟩
  simpa only [hL₂, hL₁, Fin.sum_univ_one, zero_mul, one_mul, zero_sub, L.map_zero,
    add_zero, zero_add, L, ContinuousLinearMap.proj_apply] using hE

public theorem center_eq {l : ℝ≥0∞} {h : Height} (hh : cellMean l h = 0) : center l h = h := by
  ext x
  simp only [center, hh, ContinuousMap.sub_apply, ContinuousMap.const_apply, sub_zero]

private theorem smoothed_shift {s : ℝ} (hs : 0 < s) {h : Height}
    (hC : ∃ C : ℝ, ∀ z, |h z| ≤ C) (c : ℝ) (x : Plane) :
    smoothedHeight s (h + ContinuousMap.const Plane c : Height) x = smoothedHeight s h x + c := by
  obtain ⟨C, hC⟩ := hC
  have hp := HeightHeat.average_pos hs h.continuous.measurable
    (fun z => (le_abs_self (h z)).trans (hC z)) x
  simp only [smoothedHeight, ContinuousMap.add_apply, ContinuousMap.const_apply, Real.exp_add,
    ← mul_assoc, integral_mul_const, Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp]

private theorem maximiser_shift {s : ℝ} (hs : 0 < s) {h : Height}
    (hC : ∃ C : ℝ, ∀ z, |h z| ≤ C) (c : ℝ) (x : Plane) :
    maximiser s (h + ContinuousMap.const Plane c : Height) x = maximiser s h x := by
  unfold maximiser
  congr 1
  funext y
  rw [smoothed_shift hs hC]
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, add_sub_add_right_eq_sub]

public theorem smoothed_abs_le {s : ℝ} (hs : 0 < s) {h : Height} {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) (x : Plane) : |smoothedHeight s h x| ≤ C := by
  have hzero : smoothedHeight s (0 : Height) x = 0 := by
    simp only [smoothedHeight, ContinuousMap.zero_apply, Real.exp_zero, mul_one,
      HeightHeat.kernel_mass hs, Real.log_one]
  have h1 := (smoothedHeightCalculus (0 : Height) ⟨0, by simp⟩ _ hs).2.2.2.2.2.2.2 h
    ⟨C, hC⟩ C (fun y => by simpa only [ContinuousMap.zero_apply, zero_add] using (abs_le.mp (hC y)).2) x
  have h2 := (smoothedHeightCalculus h ⟨C, hC⟩ _ hs).2.2.2.2.2.2.2 (0 : Height)
    ⟨0, by simp⟩ C (fun y => by simpa only [ContinuousMap.zero_apply, neg_le_iff_add_nonneg] using
      (abs_le.mp (hC y)).1) x
  rw [hzero] at h1 h2
  exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩

private theorem center_law (hK : StationaryKernel.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P) {t : ℝ} (ht : 0 ≤ t) :
    (μ.prod P).map (fun p : Height × Ω => center l (flow η d v ξ 0 t p.1 p.2)) = μ := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hflow := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).1
  have hcent := (Tools.continuous_center hl hlt).measurable
  ext A hA
  let Φ (h : Height) := A.indicator (1 : Height → ℝ≥0∞) (center l h)
  have hΦ : Measurable Φ := (measurable_const.indicator hA).comp hcent
  have hind := hK η d v l hd hv hdl hlt μ hμ Ω P ξ hξ 0 t ht Φ hΦ (fun h c => by simp only [Φ,
    KPZ.Foundations.StationaryShift.center_add hl hlt])
  change Measure.map (center l ∘ fun p : Height × Ω => flow η d v ξ 0 t p.1 p.2) (μ.prod P) A = _
  rw [Measure.map_apply (hcent.comp hflow) hA, ← lintegral_indicator_one (hcent.comp hflow hA)]
  calc
    _ = ∫⁻ p : Height × Ω, Φ (flow η d v ξ 0 t p.1 p.2) ∂μ.prod P := by
      apply lintegral_congr
      intro p
      by_cases hp : center l (flow η d v ξ 0 t p.1 p.2) ∈ A <;> simp [Φ, hp]
    _ = ∫⁻ h, ∫⁻ ω, Φ (flow η d v ξ 0 t h ω) ∂P ∂μ :=
      lintegral_prod _ (hΦ.comp hflow).aemeasurable
    _ = ∫⁻ h, Φ h ∂μ := hind
    _ = μ A := by
      rw [← lintegral_indicator_one hA]
      apply lintegral_congr_ae
      filter_upwards [hμ.2.1] with h hh
      simp only [Φ, center_eq hh.2]

public theorem integrable_osc (hM : StationaryMoments.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) :
    Integrable (fun h : Height => osc h) μ := by
  obtain ⟨C, hC⟩ := hM η d l hd hdl hlt 0 1 v le_rfl
  have h := (hC v hv le_rfl μ hμ).2
  have he : Integrable (fun h : Height => Real.exp (osc h)) μ := by
    apply Integrable.mono' (integrable_toReal_of_lintegral_ne_top
      (Tools.measurable_osc.exp.ennreal_ofReal.aemeasurable (μ := μ)) ?_)
      Tools.measurable_osc.exp.aestronglyMeasurable
    · exact Eventually.of_forall fun h => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    · refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono fun h => ?_).trans h)
      simpa only [one_mul] using le_add_right le_rfl
  refine he.mono' Tools.measurable_osc.aestronglyMeasurable ?_
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  filter_upwards [hμ.2.1] with h hh
  have hn : 0 ≤ osc h := by
    have := Tools.abs_center_le_osc hl hlt hh.1 (0 : Plane)
    exact (abs_nonneg _).trans this
  rw [Real.norm_of_nonneg hn]
  linarith only [Real.add_one_le_exp (osc h)]

public theorem integrable_smoothed {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {μ : Measure Height}
    (hμ : ∀ᵐ h : Height ∂μ, IsPeriodic l h ∧ cellMean l h = 0) (ho : Integrable (fun h : Height => osc h) μ)
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun h : Height => smoothedHeight s h 0) μ := by
  refine ho.mono ((maximiserMeasurable.1.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)).aestronglyMeasurable) ?_
  filter_upwards [hμ] with h hh
  rw [Real.norm_eq_abs]
  exact (smoothed_abs_le hs (fun x => by
    simpa only [center_eq hh.2] using Tools.abs_center_le_osc hl hlt hh.1 x) 0).trans (le_abs_self _)

private theorem flow_product_periodic
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ p ∂μ.prod P, IsPeriodic l (flow η d v ξ 0 t p.1 p.2) := by
  apply (Measure.ae_prod_iff_ae_ae
    ((flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).1 (Tools.measurableSet_isPeriodic l))).2
  filter_upwards [hμ.2.1] with h hh
  filter_upwards [(flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.2.1] with ω hω
  exact (hω h hh.1).1

private theorem value_comparison {r S : ℝ} (hr : 0 < r) (hS : 0 < S)
    {u u₀ h : Height} (hu : ∃ C : ℝ, ∀ x, |u x| ≤ C) (hu₀ : ∃ C : ℝ, ∀ x, |u₀ x| ≤ C)
    {M : ℝ} (hh : ∀ x, |h x| ≤ M)
    (h₁ : ∀ x, u x ≤ u₀ x + M) (h₂ : ∀ x, u₀ x ≤ u x + M) :
    ‖smoothedHeight r u 0 - smoothedHeight S h 0‖ ≤
      ‖smoothedHeight r u₀ 0 - smoothedHeight S (0 : Height) 0‖ + 2 * M := by
  have h₃ := (smoothedHeightCalculus u₀ hu₀ _ hr).2.2.2.2.2.2.2 u hu M h₁ 0
  have h₄ := (smoothedHeightCalculus u hu _ hr).2.2.2.2.2.2.2 u₀ hu₀ M h₂ 0
  have h₅ := smoothed_abs_le hS hh 0
  have hzero : smoothedHeight S (0 : Height) 0 = 0 := by
    simp only [smoothedHeight, ContinuousMap.zero_apply, Real.exp_zero, mul_one,
      HeightHeat.kernel_mass hS, Real.log_one]
  rw [hzero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [h₄, (abs_le.mp h₅).2, neg_abs_le (smoothedHeight r u₀ 0)],
    by linarith only [h₃, (abs_le.mp h₅).1, le_abs_self (smoothedHeight r u₀ 0)]⟩

private theorem integrable_prod_of_comparison {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {P : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure P]
    {Y : A × B → ℝ} {Y₀ : B → ℝ} {M : A → ℝ} (hY : Measurable Y) (hY₀ : Measurable Y₀)
    (hM : Measurable M) (hI₀ : Integrable Y₀ P) (hIM : Integrable M μ)
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂P, ‖Y (a,b)‖ ≤ ‖Y₀ b‖ + M a) : Integrable Y (μ.prod P) := by
  have hm : MeasurableSet {p : A × B | ‖Y p‖ ≤ ‖Y₀ p.2‖ + M p.1} :=
    measurableSet_le hY.norm ((hY₀.norm.comp measurable_snd).add (hM.comp measurable_fst))
  exact ((hI₀.norm.comp_snd μ).add (hIM.comp_fst P)).mono' hY.aestronglyMeasurable
    ((Measure.ae_prod_iff_ae_ae hm).2 h)

private theorem value_comparison_of_order {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r S : ℝ} (hs : 0 < r) (hS : 0 < S) (h : Height)
    (hh : IsPeriodic l h ∧ cellMean l h = 0)
    {f : Height → Height} (hω : ∀ h : Height, IsPeriodic l h →
      IsPeriodic l (f h) ∧ (∀ c : ℝ, f (h + ContinuousMap.const Plane c) =
        f h + ContinuousMap.const Plane c) ∧
      ∀ (h' : Height) (c : ℝ), IsPeriodic l h' → (∀ x, h' x ≤ h x + c) →
        ∀ x, f h' x ≤ f h x + c) :
    ‖smoothedHeight r (f h) 0 - smoothedHeight S h 0‖ ≤
      ‖smoothedHeight r (f 0) 0 - smoothedHeight S (0 : Height) 0‖ + 2 * osc h := by
  have h0 : IsPeriodic l (0 : Height) := by intro a ha x; rfl
  let u := f h
  let u₀ := f 0
  have hab (x : Plane) : |h x| ≤ osc h := by
    simpa only [center_eq hh.2] using Tools.abs_center_le_osc hl hlt hh.1 x
  have hu := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := u) (hω h hh.1).1
  have hu₀ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := u₀) (hω 0 h0).1
  have h₁ (x : Plane) : u x ≤ u₀ x + osc h := (hω 0 h0).2.2 h (osc h) hh.1 (fun y => by
    simpa only [ContinuousMap.zero_apply, zero_add] using (abs_le.mp (hab y)).2) x
  have h₂ (x : Plane) : u₀ x ≤ u x + osc h := (hω h hh.1).2.2 0 (osc h) h0 (fun y => by
    simpa only [ContinuousMap.zero_apply, neg_le_iff_add_nonneg] using (abs_le.mp (hab y)).1) x
  exact value_comparison hs hS hu hu₀ hab h₁ h₂

private theorem integrable_value_product (hV : ValueDriftCentres.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    (ho : Integrable (fun h : Height => osc h) μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P) {S T : ℝ}
    (hT : 0 ≤ T) (hTS : T < S) :
    Integrable (fun p : Height × Ω => valueAlong η d v ξ S T p.1 0 p.2) (μ.prod P) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let _ : IsProbabilityMeasure μ := hμ.1
  have hS : 0 < S := hT.trans_lt hTS
  have hs : 0 < S - T := sub_pos.mpr hTS
  have h0 : IsPeriodic l (0 : Height) := by intro a ha x; rfl
  have hf := flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 T hT
  let Y₀ := valueAlong η d v ξ S T (0 : Height) 0
  let Y (p : Height × Ω) := valueAlong η d v ξ S T p.1 0 p.2
  have hY₀ : Integrable Y₀ P := (linear_value hV hd hv hdl hlt hξ h0 hT hTS).1
  have hY : Measurable Y := by
    unfold Y valueAlong
    exact (maximiserMeasurable.1.comp ((measurable_const.prodMk hf.1).prodMk measurable_const)).sub
      (maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_const))
  have hY₀m : Measurable Y₀ := by
    change Measurable (Y ∘ fun ω => (0, ω))
    exact hY.comp (measurable_const.prodMk measurable_id)
  change Integrable Y (μ.prod P)
  refine integrable_prod_of_comparison (Y := Y) (Y₀ := Y₀) hY hY₀m (Tools.measurable_osc.const_mul 2) hY₀ (ho.const_mul 2) ?_
  filter_upwards [hμ.2.1] with h hh
  filter_upwards [hf.2.2.1] with ω hω
  exact value_comparison_of_order hl hlt hs hS h hh hω

/-- The expected energy of a maximiser at a fixed smoothing time. -/
@[expose] public noncomputable def expectedEnergy (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (μ : Measure Height) (s : ℝ) : ℝ :=
  ∫ h : Height, pairing η d v l (maximiser s h 0) (maximiser s h 0) ∂μ

@[expose] public noncomputable def energy (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (s : ℝ) (h : Height) : ℝ :=
  pairing η d v l (maximiser s h 0) (maximiser s h 0)

public theorem measurable_energy {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) :
    Measurable (fun p : ℝ × Height => energy η d v l p.1 p.2) := by
  let f (p : (ℝ × Height) × (Plane × Plane)) :=
    pairing η d v l (maximiser p.1.1 p.1.2 p.2.1) (maximiser p.1.1 p.1.2 p.2.2)
  change Measurable (f ∘ fun p => (p, (0, 0)))
  exact (maximiserMeasurable.2.2.1 η d v l hd hl).comp (measurable_id.prodMk measurable_const)

public theorem energy_bounds {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {h : Height} (hh : IsPeriodic l h) :
    0 ≤ energy η d v l s h ∧ energy η d v l s h ≤ pairPotential η d v 0 := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let m := maximiser s h 0
  let _ : IsProbabilityMeasure m :=
    (smoothedHeightCalculus h (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh) s
      hs).1 0
  let w := torusPotential η d v l
  let M := pairPotential η d v 0
  have hwB (x : Plane) : 0 ≤ w x ∧ w x ≤ M :=
    moments_periodized_pairPotential_bounds η hd hv hl hdl x
  have hB (x : Plane) : 0 ≤ ∫ y, w (x - y) ∂m ∧ (∫ y, w (x - y) ∂m) ≤ M := by
    refine ⟨integral_nonneg (fun y => (hwB (x - y)).1), ?_⟩
    have hh := integral_mono_of_nonneg (μ := m)
      (Eventually.of_forall fun y => (hwB (x - y)).1) (integrable_const M)
      (Eventually.of_forall fun y => (hwB (x - y)).2)
    simpa only [integral_const, probReal_univ, one_smul] using hh
  change 0 ≤ (∫ x, ∫ y, w (x - y) ∂m ∂m) ∧ (∫ x, ∫ y, w (x - y) ∂m ∂m) ≤ M
  refine ⟨integral_nonneg fun x => (hB x).1, ?_⟩
  have hh := integral_mono_of_nonneg (μ := m) (Eventually.of_forall fun x => (hB x).1)
    (integrable_const M) (Eventually.of_forall fun x => (hB x).2)
  simpa only [integral_const, probReal_univ, one_smul] using hh

/-- The energy in Corollary 5.3 is integrable under every stationary law. -/
public theorem integrable_energy {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun h : Height => pairing η d v l (maximiser s h 0) (maximiser s h 0)) μ := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  change Integrable (energy η d v l s) μ
  refine Integrable.of_bound ((measurable_energy hd hl).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (pairPotential η d v 0) ?_
  filter_upwards [hμ.2.1] with h hh
  obtain ⟨hn, hb⟩ := energy_bounds hd hv hdl hlt hs hh.1
  rwa [Real.norm_of_nonneg hn]

private theorem energy_center {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hl : 0 < l)
    (hlt : l < ⊤) {s : ℝ} (hs : 0 < s) {h : Height} (hh : IsPeriodic l h) :
    energy η d v l s (center l h) = energy η d v l s h := by
  have he : center l h = h + ContinuousMap.const Plane (-cellMean l h) := by
    ext x
    change h x - cellMean l h = h x + -cellMean l h
    exact sub_eq_add_neg _ _
  simp only [he, energy, maximiser_shift hs (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h
    := h) hh)]

private theorem stationary_energy_at (hK : StationaryKernel.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    (∫ p : Height × Ω, energy η d v l s (flow η d v ξ 0 t p.1 p.2) ∂μ.prod P) =
      expectedEnergy η d v l μ s := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let F (p : Height × Ω) := flow η d v ξ 0 t p.1 p.2
  have hF : Measurable F := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).1
  have he : Measurable (energy η d v l s) := by
    change Measurable ((fun p : ℝ × Height => energy η d v l p.1 p.2) ∘ fun h => (s, h))
    exact (measurable_energy hd hl).comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫ p, energy η d v l s (center l (F p)) ∂μ.prod P := by
      apply integral_congr_ae
      filter_upwards [flow_product_periodic hd hv hdl hlt hμ hξ ht] with p hp
      exact (energy_center hl hlt hs hp).symm
    _ = ∫ h, energy η d v l s h ∂(μ.prod P).map (center l ∘ F) :=
      (integral_map ((Tools.continuous_center hl hlt).measurable.comp hF).aemeasurable
        he.aestronglyMeasurable).symm
    _ = _ := by
      have hm : (μ.prod P).map (center l ∘ F) = μ := center_law hK hd hv hdl hlt hμ hξ ht
      rw [hm]
      rfl

private theorem stationary_value_mean (hV : ValueDriftCentres.Stmt) (hK : StationaryKernel.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {S T : ℝ} (hT : 0 ≤ T) (hTS : T < S)
    (hY : Integrable (fun p : Height × Ω => valueAlong η d v ξ S T p.1 0 p.2) (μ.prod P)) :
    (∫ p : Height × Ω, valueAlong η d v ξ S T p.1 0 p.2 ∂μ.prod P) =
      ∫ t in (0 : ℝ)..T, -(expectedEnergy η d v l μ (S - t)) / 2 := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let ρ := volume.restrict (Ioc 0 T)
  let F (p : ℝ × (Height × Ω)) := flow η d v ξ 0 (max 0 p.1) p.2.1 p.2.2
  have hF : Measurable F := by
    let proj (p : ℝ × (Height × Ω)) : (Ici (0 : ℝ) × Height) × Ω :=
      ((⟨max 0 p.1, le_max_left _ _⟩, p.2.1), p.2.2)
    have hproj : Measurable proj :=
      (((measurable_const.max measurable_fst).subtype_mk (h := fun _ => le_max_left _ _)).prodMk
        measurable_snd.fst).prodMk measurable_snd.snd
    exact (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).2.2.comp hproj
  let B (p : ℝ × (Height × Ω)) := -(energy η d v l (S - p.1) (F p)) / 2
  have hB : Measurable B := by
    change Measurable (fun p : ℝ × (Height × Ω) =>
      -((fun q : ℝ × Height => energy η d v l q.1 q.2) ((S - p.1), F p)) / 2)
    exact (((measurable_energy hd hl).comp ((measurable_const.sub measurable_fst).prodMk hF)).neg).div_const 2
  have hbound : ∀ᵐ p ∂ρ.prod (μ.prod P), ‖B p‖ ≤ pairPotential η d v 0 / 2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hB.norm measurable_const)).2
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    filter_upwards [flow_product_periodic hd hv hdl hlt hμ hξ ht.1.le] with p hp
    have hf : F (t,p) = flow η d v ξ 0 t p.1 p.2 := by simp only [F, max_eq_right ht.1.le]
    have hb := energy_bounds (η := η) hd hv hdl hlt (sub_pos.mpr (ht.2.trans_lt hTS))
      (show IsPeriodic l (F (t,p)) from hf ▸ hp)
    show ‖B (t,p)‖ ≤ _
    dsimp only [B]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hb.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right hb.2 (by norm_num)
  have hBi : Integrable B (ρ.prod (μ.prod P)) := Integrable.of_bound hB.aestronglyMeasurable _ hbound
  let C (q : (ℝ × Height) × Ω) := B (q.1.1, q.1.2, q.2)
  have hCi : Integrable C ((ρ.prod μ).prod P) :=
    (measurePreserving_prodAssoc ρ μ P).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding |>.2 hBi
  have hJ : Integrable (fun q : ℝ × Height => ∫ ω, C (q,ω) ∂P) (ρ.prod μ) :=
    hCi.integral_prod_left
  rw [integral_prod _ hY, intervalIntegral.integral_of_le hT]
  calc
    _ = ∫ h, ∫ t, ∫ ω, C ((t,h),ω) ∂P ∂ρ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hμ.2.1] with h hh
      rw [(linear_value hV hd hv hdl hlt hξ hh.1 hT hTS).2, intervalIntegral.integral_of_le hT]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp only [C, B, F, max_eq_right ht.1.le, energy]
    _ = ∫ t, ∫ h, ∫ ω, C ((t,h),ω) ∂P ∂μ ∂ρ :=
      (integral_prod_symm _ hJ).symm.trans (integral_prod _ hJ)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have hBsec : Integrable (fun p : Height × Ω => B (t,p)) (μ.prod P) := by
        refine Integrable.of_bound (hB.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (pairPotential η d v 0 / 2) ?_
        filter_upwards [flow_product_periodic hd hv hdl hlt hμ hξ ht.1.le] with p hp
        have hb := energy_bounds (η := η) hd hv hdl hlt (sub_pos.mpr (ht.2.trans_lt hTS)) hp
        simp only [B, F, max_eq_right ht.1.le, Real.norm_eq_abs, abs_div, abs_neg,
          abs_of_nonneg hb.1, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        exact div_le_div_of_nonneg_right hb.2 (by norm_num)
      change (∫ h, ∫ ω, B (t,h,ω) ∂P ∂μ) = _
      rw [← integral_prod _ hBsec]
      simp only [B, F, max_eq_right ht.1.le, integral_div, integral_neg,
        stationary_energy_at hK hd hv hdl hlt hμ hξ ht.1.le (sub_pos.mpr (ht.2.trans_lt hTS))]

/-- The expected smoothed height at the origin under the centered law. -/
@[expose] public noncomputable def expectedHeight (μ : Measure Height) (s : ℝ) : ℝ :=
  ∫ h : Height, smoothedHeight s h 0 ∂μ

/-- The stationary spatial mean increment from the value identity at smoothing times `S - T` and `S`. -/
public theorem stationary_mean_increment (hV : ValueDriftCentres.Stmt) (hK : StationaryKernel.Stmt)
    (hM : StationaryMoments.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {S T : ℝ} (hT : 0 ≤ T) (hTS : T < S) :
    let Δ (p : Height × Ω) := cellMean l (flow η d v ξ 0 T p.1 p.2) - cellMean l p.1
    Integrable Δ (μ.prod P) ∧
    ∫ p, Δ p ∂μ.prod P = expectedHeight μ S - expectedHeight μ (S - T) -
      (∫ t in (0 : ℝ)..T, expectedEnergy η d v l μ (S - t)) / 2 := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hS := hT.trans_lt hTS
  have hs := sub_pos.mpr hTS
  have ho := integrable_osc hM hd hv hdl hlt hμ
  let F (p : Height × Ω) := flow η d v ξ 0 T p.1 p.2
  have hF : Measurable F := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 T hT).1
  let Y (p : Height × Ω) := valueAlong η d v ξ S T p.1 0 p.2
  let A (p : Height × Ω) := smoothedHeight (S - T) (center l (F p)) 0
  let B (p : Height × Ω) := smoothedHeight S p.1 0
  intro Δ
  have hY : Integrable Y (μ.prod P) := integrable_value_product hV hd hv hdl hlt hμ ho hξ hT hTS
  have hsm (r : ℝ) : Measurable (fun h : Height => smoothedHeight r h 0) := by
    change Measurable ((fun p : (ℝ × Height) × Plane => smoothedHeight p.1.1 p.1.2 p.2) ∘
      fun h => ((r, h), 0))
    exact maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hc : Measurable (center l ∘ F) := (Tools.continuous_center hl hlt).measurable.comp hF
  have hcm : (μ.prod P).map (center l ∘ F) = μ := center_law hK hd hv hdl hlt hμ hξ hT
  have hA : Integrable A (μ.prod P) := by
    change Integrable ((fun h : Height => smoothedHeight (S - T) h 0) ∘ center l ∘ F) _
    apply Integrable.comp_measurable _ hc
    rw [hcm]
    exact integrable_smoothed hl hlt hμ.2.1 ho hs
  have hB : Integrable B (μ.prod P) := (integrable_smoothed hl hlt hμ.2.1 ho hS).comp_fst P
  have hEq : (fun p => Y p + B p - A p) =ᵐ[μ.prod P] Δ := by
    filter_upwards [flow_product_periodic hd hv hdl hlt hμ hξ hT,
      Measure.quasiMeasurePreserving_fst.ae hμ.2.1] with p hp hh
    have hc' : center l (F p) = F p + ContinuousMap.const Plane (-cellMean l (F p)) := by
      ext x
      exact sub_eq_add_neg _ _
    have hp' : IsPeriodic l (F p) := hp
    have hshift := smoothed_shift hs (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := _)
      hp') (-cellMean l (F p)) 0
    simp only [A, B, hc', hshift, Y, valueAlong, Δ, F, hh.2]
    ring
  refine ⟨((hY.add hB).sub hA).congr hEq, ?_⟩
  have hEA : (∫ p, A p ∂μ.prod P) = expectedHeight μ (S - T) :=
    ((integral_map hc.aemeasurable (hsm (S - T)).aestronglyMeasurable).symm).trans
      (congrArg (fun ν : Measure Height => ∫ h : Height, smoothedHeight (S - T) h 0 ∂ν) hcm)
  have hEB : (∫ p, B p ∂μ.prod P) = expectedHeight μ S := by
    rw [integral_prod _ hB]
    simp only [B, integral_const, probReal_univ, one_smul, expectedHeight]
  rw [integral_congr_ae hEq.symm]
  change (∫ p, ((Y + B) - A) p ∂μ.prod P) = _
  rw [integral_sub' (hY.add hB) hA]
  change ((∫ p, (Y + B) p ∂μ.prod P) - ∫ p, A p ∂μ.prod P) = _
  rw [integral_add' hY hB, hEA, hEB]
  have hEY : (∫ p, Y p ∂μ.prod P) =
      ∫ t in (0 : ℝ)..T, -(expectedEnergy η d v l μ (S - t)) / 2 :=
    stationary_value_mean hV hK hd hv hdl hlt hμ hξ hT hTS hY
  rw [hEY]
  simp only [intervalIntegral.integral_div, intervalIntegral.integral_neg]
  ring

end KPZ.ValueProof
