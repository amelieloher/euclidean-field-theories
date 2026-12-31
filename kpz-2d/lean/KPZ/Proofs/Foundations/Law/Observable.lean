module

public import KPZ.Statements.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Law.Approx
import KPZ.Proofs.Foundations.Law.Conv
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Covariance
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# The observable of `A`

Proof of `KPZ.Foundations.GrowthObservable.Stmt`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

private theorem lintegral_pos_of_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ ≠ 0) {f : α → ℝ≥0∞} (hf : Measurable f) (h : ∀ x, 0 < f x) :
    0 < ∫⁻ x, f x ∂μ := by
  have : Function.support f = univ := eq_univ_of_forall fun x => (h x).ne'
  rw [lintegral_pos_iff_support hf, this]
  exact Measure.measure_univ_pos.2 hμ

private theorem observable_gt {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 < T) :
    ∀ᵐ ω ∂P, smoothedHeight 1 (fun y => pointHeight η d v ξ (T - 1) y ω) 0 =
      Real.log (heatKernel T 0) + twoEndedHeight η d v ξ 0 T 0 0 ω := by
  have hl : (0 : ℝ≥0∞) < ⊤ := ENNReal.zero_lt_top
  have hdl : ENNReal.ofReal d ≤ ⊤ := le_top
  filter_upwards [(twoEndedConvex η d v ⊤ hd hv hdl Ω P ξ hξ 0 T (by linarith)).1] with ω hω
  have hF := twoEndedForms η d v ⊤ hd hv hdl Ω P ξ hξ 0 T (by linarith) 0 0 ω
  simp only [zero_add, sub_zero, sub_self] at hF
  set M := twoEndedMass η d v ξ 0 T 0 0 ω with hM
  set H0 := twoEndedHeight η d v ξ 0 T 0 0 ω with hH0
  have hMe : M = ENNReal.ofReal (Real.exp H0) := hω 0 0
  have hT1 : 0 < T - 1 - 1 := by linarith
  let W : Path → ℝ≥0∞ := fun X =>
    ENNReal.ofReal (weight η d v ξ (Icc 1 (T - 1) ∩ Icc 1 (T - 1)) X ω)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (Measurability.measurable_weight_path η hd hv hl hξ.measurable_uncurry
      (measurableSet_Icc.inter measurableSet_Icc)
      ((Metric.isBounded_Icc 1 (T - 1)).subset inter_subset_left) ω)
  have hWpos (X : Path) : 0 < W X := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  let K : Plane → Plane → ℝ≥0∞ := fun x y =>
    transitionKernel η d v ξ (Icc 1 (T - 1)) 1 (T - 1) x y ω
  have hKm : Measurable fun q : Plane × Plane => K q.1 q.2 := by
    have hi := Measurability.measurable_lintegral_bridge 1 (T - 1) (Ω := Ω)
      (f := fun p => W p.2) (hW.comp measurable_snd)
    exact ((KPZ.measurable_ofReal_heatKernel (T - 1 - 1)).comp (measurable_snd.sub
      measurable_fst)).mul
      (hi.comp (measurable_id.prodMk (measurable_const (a := ω))))
  have hKpos (x y : Plane) : 0 < K x y := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (KPZ.Foundations.HeightHeat.kernel_pos hT1
      _)).ne' ?_
    exact (lintegral_pos_of_pos (IsProbabilityMeasure.ne_zero _) hW hWpos).ne'
  let A : Plane → ℝ≥0∞ := fun y => ∫⁻ x, K x y * ENNReal.ofReal (heatKernel 1 x)
  have hAm : Measurable A := by
    refine Measurable.lintegral_prod_left' (f := fun q : Plane × Plane =>
      K q.1 q.2 * ENNReal.ofReal (heatKernel 1 q.1)) (hKm.mul ((KPZ.measurable_ofReal_heatKernel
        1).comp measurable_fst))
  have hApos (y : Plane) : 0 < A y := by
    refine lintegral_pos_of_pos (NeZero.ne (volume : Measure Plane)) ?_ fun x => ENNReal.mul_pos (hKpos x y).ne'
      (ENNReal.ofReal_pos.2 (KPZ.Foundations.HeightHeat.kernel_pos one_pos _)).ne'
    exact (hKm.comp (measurable_id.prodMk measurable_const)).mul
      (KPZ.measurable_ofReal_heatKernel 1)
  have hE1 : ENNReal.ofReal (heatKernel T 0) * M =
      ∫⁻ y, ENNReal.ofReal (heatKernel 1 (0 - y)) * A y := by
    rw [hF]
    have hm : Measurable (Function.uncurry fun x y : Plane => ENNReal.ofReal (heatKernel 1 x) *
        K x y * ENNReal.ofReal (heatKernel 1 (0 - y))) :=
      (((KPZ.measurable_ofReal_heatKernel 1).comp measurable_fst).mul hKm).mul
        ((KPZ.measurable_ofReal_heatKernel 1).comp (measurable_snd.const_sub 0))
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => by ring
  have hMtop : M ≠ ⊤ := by rw [hMe]; exact ENNReal.ofReal_ne_top
  have hlt : (∫⁻ y, ENNReal.ofReal (heatKernel 1 (0 - y)) * A y) ≠ ⊤ := by
    rw [← hE1]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMtop
  have hmeas : Measurable fun y => ENNReal.ofReal (heatKernel 1 (0 - y)) * A y :=
    ((KPZ.measurable_ofReal_heatKernel 1).comp (measurable_const.sub measurable_id)).mul hAm
  have hAfin : ∀ᵐ y : Plane, A y < ⊤ := by
    filter_upwards [ae_lt_top hmeas hlt] with y hy
    refine lt_top_iff_ne_top.2 fun h => hy.ne ?_
    rw [h]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (KPZ.Foundations.HeightHeat.kernel_pos one_pos
      _)).ne'
  have hexp (y : Plane) (hy : A y < ⊤) :
      Real.exp (pointHeight η d v ξ (T - 1) y ω) = (A y).toReal := by
    have hne : T - 1 ≠ 1 := by intro h; linarith
    simp only [pointHeight, hne, ite_false]
    exact Real.exp_log (ENNReal.toReal_pos (hApos y).ne' hy.ne)
  have hint : ∫ y : Plane, heatKernel 1 (0 - y) * Real.exp (pointHeight η d v ξ (T - 1) y ω) =
      heatKernel T 0 * Real.exp H0 := by
    calc _ = ∫ y : Plane, (ENNReal.ofReal (heatKernel 1 (0 - y)) * A y).toReal := by
          refine integral_congr_ae ?_
          filter_upwards [hAfin] with y hy
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (KPZ.Foundations.HeightHeat.kernel_pos
            one_pos _).le, hexp y hy]
      _ = (∫⁻ y, ENNReal.ofReal (heatKernel 1 (0 - y)) * A y).toReal :=
          integral_toReal hmeas.aemeasurable (by
            filter_upwards [ae_lt_top hmeas hlt] with y hy using hy)
      _ = (ENNReal.ofReal (heatKernel T 0) * M).toReal := by rw [hE1]
      _ = _ := by
          rw [hMe, ENNReal.toReal_mul, ENNReal.toReal_ofReal
            (KPZ.Foundations.HeightHeat.kernel_pos (by linarith) _).le,
            ENNReal.toReal_ofReal (Real.exp_pos _).le]
  unfold smoothedHeight
  rw [hint, Real.log_mul (KPZ.Foundations.HeightHeat.kernel_pos (by linarith) _).ne'
    (Real.exp_pos _).ne', Real.log_exp]

private theorem ae_xi_zero {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) :
    ∀ᵐ ω ∂P, ξ 0 ω = 0 := by
  have hi : Integrable (fun ω => ξ 0 ω * ξ 0 ω) P :=
    (Law.memLp_two hξ 0).integrable_mul (Law.memLp_two hξ 0)
  have h0 : ∫ ω, ξ 0 ω * ξ 0 ω ∂P = 0 := by simp [hξ.integral_mul]
  have := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (ξ 0 ω)) hi).1 h0
  filter_upwards [this] with ω hω
  exact mul_self_eq_zero.1 hω

private theorem zero_middle {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (ξ : NoiseSpace l → Ω → ℝ) (x y : Plane) (ω : Ω) :
    twoEndedMass η d v ξ 0 2 x y ω = ENNReal.ofReal (Real.exp (ξ 0 ω)) := by
  have hI : Icc ((0 : ℝ) + 1) (2 - 1) ∩ Icc 0 2 = {1} := by
    ext z
    simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      linarith
    · rintro rfl
      norm_num
  have hz (X : Path) : pathProfile η d v l {(1 : ℝ)} X = 0 := by
    have h := Profile.inner_profile η hd hv hl (measurableSet_singleton (1 : ℝ))
      (by simp) (measurableSet_singleton (1 : ℝ)) (by simp) X X
    rw [inter_self] at h
    simpa using h
  rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac, hI]
  simp only [weight, hz, measure_singleton, ENNReal.toReal_zero, mul_zero,
    zero_div, sub_zero, lintegral_const, measure_univ, mul_one]

private theorem observable_two {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) :
    ∀ᵐ ω ∂P, smoothedHeight 1 (fun y => pointHeight η d v ξ (2 - 1) y ω) 0 =
      Real.log (heatKernel 2 0) + twoEndedHeight η d v ξ 0 2 0 0 ω := by
  have hl : (0 : ℝ≥0∞) < ⊤ := ENNReal.zero_lt_top
  have hdl : ENNReal.ofReal d ≤ ⊤ := le_top
  filter_upwards [(twoEndedConvex η d v ⊤ hd hv hdl Ω P ξ hξ 0 2 (by norm_num)).1,
    ae_xi_zero hξ] with ω hω h0
  have hm := hω 0 0
  rw [zero_middle η hd hv hl ξ 0 0 ω, h0, Real.exp_zero, ENNReal.ofReal_one,
    eq_comm, ENNReal.ofReal_eq_one, Real.exp_eq_one_iff] at hm
  rw [hm, add_zero]
  unfold smoothedHeight
  have hp (y : Plane) : Real.exp (pointHeight η d v ξ (2 - 1) y ω) = heatKernel 1 y := by
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, pointHeight, ite_true]
    exact Real.exp_log (KPZ.Foundations.HeightHeat.kernel_pos one_pos y)
  simp only [hp]
  rw [Law.integral_heat_mul_heat]

/-- **The observable of `A`.** -/
public theorem growthObservable : GrowthObservable.Stmt := by
  intro η d v hd hv Ω _ P _ ξ hξ T hT
  have hae : (fun ω => smoothedHeight 1 (fun y => pointHeight η d v ξ (T - 1) y ω) 0) =ᵐ[P]
      fun ω => Real.log (heatKernel T 0) + twoEndedHeight η d v ξ 0 T 0 0 ω := by
    rcases hT.eq_or_lt with rfl | hT'
    · exact observable_two hd hv hξ
    · exact observable_gt hd hv hξ hT'
  refine ⟨?_, hae⟩
  have h := twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ 0 T (by linarith) 0 0 2
    (by simp)
  exact ((memLp_const (Real.log (heatKernel T 0))).add h).ae_eq hae.symm

end KPZ.Foundations
