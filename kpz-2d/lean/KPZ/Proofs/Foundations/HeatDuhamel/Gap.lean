module

public import KPZ.Proofs.Foundations.HeatDuhamel.Differentiate
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Contraction
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Sec05.Value.Cell
import Mathlib.MeasureTheory.Group.Integral
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Common.Cell

/-! The heat gap of Step 2 of the proof of Lemma 7.1 from the torus oscillation estimate. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.HeatDuhamel

open HeightHeat

private theorem heatFlow_eq_heatAverage {s : ℝ} (hs : 0 < s) (f : Plane → ℝ) (x : Plane) :
    heatFlow s f x = heatAverage s f x := by
  rw [heatFlow, ite_eq_left hs, heatAverage]
  have h := (Measure.measurePreserving_sub_left (volume : Measure Plane) x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding (fun y => heatKernel s (x-y) * f y)
  simpa only [Function.comp_apply, sub_sub_cancel] using h

private theorem norm_integral_shift {μ : Measure Plane} {w : Plane → ℝ}
    (hw : Integrable w μ) (hw₀ : ∀ y, 0 ≤ w y) {f : Plane → ℝ} {j : ℕ}
    (hf : ContDiff ℝ (j : ℕ∞) f) {K : ℝ}
    (hK : ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ K) :
    ContDiff ℝ (j : ℕ∞) (fun x => ∫ y, w y * f (x-y) ∂μ) ∧
      ∀ i ≤ j, ∀ x, iteratedFDeriv ℝ i (fun x => ∫ y, w y * f (x-y) ∂μ) x =
        ∫ y, w y • iteratedFDeriv ℝ i f (x-y) ∂μ := by
  have he (i : ℕ) (hi : i ≤ j) (x y : Plane) :
      iteratedFDeriv ℝ i (fun z => w y * f (z-y)) x =
        w y • iteratedFDeriv ℝ i f (x-y) := by
    have hc : ContDiff ℝ (i : ℕ∞) (fun z => f (z - y)) :=
      (hf.of_le (by exact_mod_cast hi)).comp (contDiff_id.sub contDiff_const)
    simp only [← smul_eq_mul]
    rw [iteratedFDeriv_const_smul_apply' hc.contDiffAt]
    simp only [sub_eq_add_neg, iteratedFDeriv_comp_add_right]
  have him (i : ℕ) (hi : i ≤ j) (x : Plane) :
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ i (fun z => w y * f (z-y)) x) μ := by
    simp_rw [he i hi]
    apply hw.aestronglyMeasurable.smul
    exact ((hf.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hb : ∀ᵐ y ∂μ, ContDiff ℝ (j : ℕ∞) (fun z => w y * f (z-y)) ∧
      ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (fun z => w y * f (z-y)) x‖ ≤ w y * K := by
    refine Filter.Eventually.of_forall fun y => ⟨?_, fun i hi x => ?_⟩
    · exact contDiff_const.mul (hf.comp (contDiff_id.sub contDiff_const))
    · rw [he i hi, norm_smul, Real.norm_of_nonneg (hw₀ y)]
      exact mul_le_mul_of_nonneg_left (hK i hi _) (hw₀ y)
  obtain ⟨hc, hd⟩ := integral_iteratedFDeriv (hw.mul_const K) him hb
  refine ⟨hc, fun i hi x => ?_⟩
  rw [hd i hi]
  simp_rw [he i hi]

theorem heatFlow_contDiff_iterated {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} {j : ℕ} (hf : ContDiff ℝ (j : ℕ∞) f) (hp : IsPeriodic l f)
    {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ (j : ℕ∞) (heatFlow s f) ∧
      ∀ i ≤ j, ∀ x, iteratedFDeriv ℝ i (heatFlow s f) x =
        ∫ y, heatKernel s y • iteratedFDeriv ℝ i f (x-y) := by
  have he : heatFlow s f = fun x => ∫ y, heatKernel s y * f (x - y) := by
    funext x
    rw [heatFlow, ite_eq_left hs]
  rw [he]
  exact norm_integral_shift (KPZ.integrable_heatKernel hs) (fun y => (kernel_pos hs y).le)
    hf (fun _ hi x => norm_iterated_le_toReal hi (spatialCnNorm_lt_top hl hlt hf hp) x)

theorem heatFlow_periodic {f : Plane → ℝ} {l : ℝ≥0∞} (hp : IsPeriodic l f) (s : ℝ) :
    IsPeriodic l (heatFlow s f) := by
  intro a ha x
  by_cases hs : 0 < s
  · simp only [heatFlow, ite_eq_left hs, add_sub_right_comm x a, hp a ha]
  · simpa only [heatFlow, ite_eq_right hs] using hp a ha x

theorem integrable_cell_of_bound {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hm : Measurable f) {K : ℝ} (hK : ∀ x, ‖f x‖ ≤ K) :
    IntegrableOn f (cell l) := by
  let : IsFiniteMeasure (volume.restrict (cell l)) := KPZ.isFiniteMeasure_cell hl hlt
  exact (integrable_const K).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hK)

theorem cellMean_heatFlow {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hm : Measurable f) (hp : IsPeriodic l f)
    {K : ℝ} (hK : ∀ x, ‖f x‖ ≤ K) (s : ℝ) :
    cellMean l (heatFlow s f) = cellMean l f := by
  by_cases hs : 0 < s
  · unfold cellMean
    simp only [heatFlow, ite_eq_left hs]
    congr 1
    let ν := (volume : Measure Plane).restrict (cell l)
    let : IsFiniteMeasure ν := KPZ.isFiniteMeasure_cell hl hlt
    have hi : Integrable (fun z : Plane × Plane => heatKernel s z.2 * f (z.1 - z.2))
        (ν.prod volume) := by
      have hg : Measurable (fun z : Plane × Plane => heatKernel s z.2 * f (z.1 - z.2)) := by
        apply Measurable.mul
        · unfold heatKernel
          fun_prop
        · exact hm.comp (measurable_fst.sub measurable_snd)
      refine ((integrable_const (μ := ν) K).mul_prod (KPZ.integrable_heatKernel hs)).mono'
        hg.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      rw [norm_mul, Real.norm_of_nonneg (kernel_pos hs z.2).le, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK _) (kernel_pos hs _).le
    rw [integral_integral_swap hi]
    simp_rw [integral_const_mul, sub_eq_add_neg, KPZ.ValueProof.integral_cell_translate hl hlt hp]
    rw [integral_mul_const, KPZ.integral_heatKernel hs, one_mul]
  · congr 1
    funext x
    rw [heatFlow, ite_eq_right hs]

private theorem derivative_cellMean_zero {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} {j i : ℕ} (hf : ContDiff ℝ (j : ℕ∞) f) (hp : IsPeriodic l f)
    (hi : i ≤ j) (hi₀ : i ≠ 0) (v : Fin i → Plane) :
    cellMean l (fun y => iteratedFDeriv ℝ i f y v) = 0 := by
  let μ := (volume : Measure Plane).restrict (cell l)
  let : IsFiniteMeasure μ := KPZ.isFiniteMeasure_cell hl hlt
  have he : (fun x : Plane => ∫ y, (1 : ℝ) * f (x-y) ∂μ) =
      fun _ => ∫ y, f (-y) ∂μ := by
    funext x
    simp only [one_mul]
    have hper : IsPeriodic l (fun y => f (-y)) := by
      intro a ha y
      change f (-(y+a)) = f (-y)
      rw [neg_add, hp (-a) (WeightAux.neg_mem_lattice ha)]
    simpa only [sub_eq_add_neg, neg_add, neg_neg, add_comm x] using
      KPZ.ValueProof.integral_cell_translate hl hlt (f := fun y => f (-y)) hper (-x)
  have hc := norm_integral_shift (μ := μ) (w := fun _ => 1) (integrable_const _)
    (fun _ => zero_le_one) hf
    (fun _ hk x => norm_iterated_le_toReal hk (spatialCnNorm_lt_top hl hlt hf hp) x)
  have h0 := hc.2 i hi (0 : Plane)
  rw [he, iteratedFDeriv_const_of_ne hi₀] at h0
  have hInt : Integrable (fun y => iteratedFDeriv ℝ i f (0-y)) μ := by
    refine (integrable_const (spatialCnNorm j f).toReal).mono' ?_
      (Filter.Eventually.of_forall fun y =>
        norm_iterated_le_toReal hi (spatialCnNorm_lt_top hl hlt hf hp) _)
    exact ((hf.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  simp only [one_smul] at h0
  have hv := congrArg (fun m : Plane [×i]→L[ℝ] ℝ => m v) h0
  rw [ContinuousMultilinearMap.integral_apply hInt] at hv
  change 0 = ∫ y, iteratedFDeriv ℝ i f (0-y) v ∂μ at hv
  have hneg : MeasurePreserving (fun y : Plane => -y) μ μ := by
    have heq : (fun y : Plane => -y) ⁻¹' cell l = cell l := by
      ext y
      simp only [Set.mem_preimage, cell, Set.mem_ofPred_eq, PiLp.neg_apply, abs_neg]
    have hn := (Measure.measurePreserving_neg (volume : Measure Plane)).restrict_preimage
      (KPZ.Maps.measurableSet_cell l)
    rwa [heq] at hn
  have hswap := hneg.integral_comp (Homeomorph.neg Plane).measurableEmbedding
    (fun y => iteratedFDeriv ℝ i f y v)
  simp only [zero_sub] at hv
  rw [hswap] at hv
  change (l.toReal ^ 2)⁻¹ * (∫ y, iteratedFDeriv ℝ i f y v ∂μ) = 0
  rw [← hv, mul_zero]

private theorem scalar_gap {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧
      ∀ {f : Plane → ℝ}, Continuous f → IsPeriodic l f → cellMean l f = 0 →
        ∀ {K : ℝ}, (∀ x, |f x| ≤ K) → ∀ {s : ℝ}, 0 < s →
          ∀ x, |heatFlow s f x| ≤ D * Real.exp (-c * s) * K := by
  obtain ⟨c, A, hc, hA, hg⟩ := heatAverage_decay (ENNReal.toReal_pos hl.ne' hlt.ne)
  let D := max A (Real.exp (c / 4))
  have hD : 1 ≤ D := (Real.one_le_exp (by positivity)).trans (le_max_right _ _)
  refine ⟨c, D, hc, hD, ?_⟩
  intro f hf hp hm K hK s hs x
  have hK0 := (abs_nonneg _).trans (hK x)
  rw [heatFlow_eq_heatAverage hs]
  by_cases ht : 1 / 4 ≤ s
  · have hcont : Continuous (heatAverage s f) := by
      have hh := heatFlow_contDiff_iterated hl hlt (contDiff_zero.mpr hf) hp hs
      have he : heatFlow s f = heatAverage s f := funext (heatFlow_eq_heatAverage hs f)
      exact he ▸ hh.1.continuous
    let H : Height := ⟨heatAverage s f, hcont⟩
    have hmean : cellMean l H = 0 := by
      change cellMean l (heatAverage s f) = 0
      rw [← show heatFlow s f = heatAverage s f from funext (heatFlow_eq_heatAverage hs f),
        cellMean_heatFlow hl hlt hf.measurable hp hK s, hm]
    have hb (y : Plane) := abs_le.mp (hg hf.measurable hp hK ht x y)
    have h := Tools.cellMean_mem_Icc hl hlt (h := H)
      (m := heatAverage s f x - A * K * Real.exp (-c * s))
      (M := heatAverage s f x + A * K * Real.exp (-c * s))
      (fun y => by dsimp only [H, ContinuousMap.coe_mk]; linarith only [(hb y).2])
      (fun y => by dsimp only [H, ContinuousMap.coe_mk]; linarith only [(hb y).1])
    rw [hmean] at h
    have hx : |heatAverage s f x| ≤ A * K * Real.exp (-c * s) :=
      abs_le.mpr ⟨by linarith only [h.2], by linarith only [h.1]⟩
    refine hx.trans ?_
    rw [mul_right_comm A]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hK0
  · have hb := heatAverage_bounds hs hf.measurable (fun y => (abs_le.mp (hK y)).1)
      (fun y => (abs_le.mp (hK y)).2) x
    refine (abs_le.mpr hb).trans ?_
    have he : 1 ≤ D * Real.exp (-c * s) := by
      calc
        1 ≤ Real.exp (c / 4 + -c * s) := Real.one_le_exp (by nlinarith only [hc, lt_of_not_ge ht])
        _ = Real.exp (c / 4) * Real.exp (-c * s) := Real.exp_add ..
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he hK0

theorem heat_gap {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ {j : ℕ} {f : Plane → ℝ},
      ContDiff ℝ (j : ℕ∞) f → IsPeriodic l f → cellMean l f = 0 →
      ∀ s : ℝ, 0 ≤ s →
      spatialCnNorm j (heatFlow s f) ≤ ENNReal.ofReal (D * Real.exp (-c * s)) *
        spatialCnNorm j f := by
  obtain ⟨c, D, hc, hD, hgap⟩ := scalar_gap hl hlt
  refine ⟨c, D, hc, hD, ?_⟩
  intro j f hf hp hm s hs
  by_cases hs' : 0 < s
  · let K := (spatialCnNorm j f).toReal
    have hfin := spatialCnNorm_lt_top hl hlt hf hp
    have hK (i : ℕ) (hi : i ≤ j) (x : Plane) :
        ‖iteratedFDeriv ℝ i f x‖ ≤ K := norm_iterated_le_toReal hi hfin x
    conv_rhs => rw [← ENNReal.ofReal_toReal hfin.ne]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ D * Real.exp (-c * s))]
    unfold spatialCnNorm
    refine iSup_le fun i => iSup_le fun x => ?_
    have hi := Nat.le_of_lt_succ i.isLt
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    let F (y : Plane) := iteratedFDeriv ℝ (i : ℕ) f y v
    have hF : Continuous F :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i : ℕ) => Plane) ℝ v).continuous.comp
        (hf.continuous_iteratedFDeriv (by exact_mod_cast hi))
    have hFp : IsPeriodic l F := fun a ha y =>
      congrArg (fun m : Plane [×(i : ℕ)]→L[ℝ] ℝ => m v) (iterated_periodic hp _ a ha y)
    have hFm : cellMean l F = 0 := by
      by_cases h0 : (i : ℕ) = 0
      · have he : F = f := by
          funext y
          dsimp only [F]
          clear hF hFp F
          revert v
          rw [h0]
          exact iteratedFDeriv_zero_apply
        rw [he, hm]
      · exact derivative_cellMean_zero hl hlt hf hp hi h0 v
    have hFbound (y : Plane) : |F y| ≤ K * ∏ k, ‖v k‖ :=
      ((iteratedFDeriv ℝ (i : ℕ) f y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hK _ hi y) (by positivity))
    have hInt : Integrable (fun y => heatKernel s y • iteratedFDeriv ℝ (i : ℕ) f (x-y)) := by
      refine ((KPZ.integrable_heatKernel hs').mul_const K).mono' ?_
        (Filter.Eventually.of_forall fun y => ?_)
      · refine (KPZ.integrable_heatKernel hs').aestronglyMeasurable.smul ?_
        exact ((hf.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      · rw [norm_smul, Real.norm_of_nonneg (kernel_pos hs' y).le]
        exact mul_le_mul_of_nonneg_left (hK _ hi _) (kernel_pos hs' _).le
    rw [(heatFlow_contDiff_iterated hl hlt hf hp hs').2 _ hi x,
      ContinuousMultilinearMap.integral_apply hInt]
    change |∫ y, heatKernel s y * F (x-y)| ≤ _
    rw [← show heatFlow s F x = ∫ y, heatKernel s y * F (x-y) by rw [heatFlow, ite_eq_left hs'],
      mul_assoc]
    exact hgap hF hFp hFm hFbound hs' x
  · have hz : s = 0 := le_antisymm (le_of_not_gt hs') hs
    have he : heatFlow s f = f := by
      funext x
      rw [heatFlow, ite_eq_right hs']
    rw [he, hz, mul_zero, Real.exp_zero, mul_one]
    exact le_mul_of_one_le_left' (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hD)

end KPZ.Foundations.HeatDuhamel
