module

import KPZ.Proofs.Sec11.LimitIndependence.KernelSlice
import KPZ.Proofs.Sec11.LimitMaximum.Anchor
public import KPZ.Proofs.Sec11.Units.Scale
import KPZ.Proofs.Sec11.Units.Distribution
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Change the prelimit duration while keeping the noise and stationary solution fixed.
Spatial precomposition and multiplication are continuous in the compact-open topology. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.Units

variable {η : Mollifier} {Cw δ cStar G : ℝ}

theorem height_slice_aemeasurable (B : StationaryScale η Cw) (t : ℝ) :
    AEMeasurable (B.heightSlice t) B.P := by
  let ev (h : Height) (i : ℕ) := h (denseSeq Plane i)
  have he : MeasurableEmbedding ev :=
    (Measurable.of_eval fun i => ContinuousMap.measurable_eval (denseSeq Plane i)).measurableEmbedding
      (fun h g hEq => ContinuousMap.ext fun y => congrFun
        (h.continuous.ext_on (denseRange_denseSeq Plane) g.continuous
          (by rintro _ ⟨i, rfl⟩; exact congrFun hEq i)) y)
  apply he.aemeasurable_comp_iff.mp
  have hm (u : ℝ) (x : Plane) : Measurable fun ω => smoothedHeight 1 (B.H u ω) x :=
    Foundations.maximiserMeasurable.1.comp
      ((measurable_const.prodMk (B.stationary.measurable u)).prodMk measurable_const)
  have hmeas : Measurable fun (ω : B.Ω) (i : ℕ) =>
      (smoothedHeight 1 (B.H (B.T * t) ω) (B.radius η • denseSeq Plane i) -
        smoothedHeight 1 (B.H 0 ω) 0 -
        velocity η B.d B.v B.Pp B.ξp * (B.T * t)) / B.size η B.T :=
    Measurable.of_eval fun i => (((hm _ _).sub (hm _ _)).sub measurable_const).div_const _
  exact hmeas.aemeasurable.congr ((KPZ.stationaryScale_heightSlice_apply_ae B t).mono fun _ h =>
    funext fun i => (h _).symm)

private def stretchTime (r : ℝ) (hr : 0 < r) (st : OrderedTimes) : OrderedTimes :=
  ⟨(r * st.1.1, r * st.1.2), mul_lt_mul_of_pos_left st.2 hr⟩

private def stretchSpace (b : ℝ) : C(Plane, Plane) :=
  ⟨fun x => b • x, by fun_prop⟩

private def stretchPair (b : ℝ) : C(Plane × Plane, Plane × Plane) :=
  ⟨fun z => (b • z.1, b • z.2), by fun_prop⟩

private theorem continuous_stretchSpace : Continuous stretchSpace :=
  by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ℝ × Plane => z.1 • z.2)
  fun_prop

private theorem continuous_stretchPair : Continuous stretchPair :=
  by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ℝ × (Plane × Plane) => (z.1 • z.2.1, z.1 • z.2.2))
  fun_prop

private def reunit {k m : ℕ} (a : ((Fin k → KernelSlice) × (Fin m → Height)) × (ℝ × ℝ)) :
    (Fin k → KernelSlice) × (Fin m → Height) :=
  (fun i => a.2.1 • (a.1.1 i).comp (stretchPair a.2.2),
    fun j => a.2.1 • (a.1.2 j).comp (stretchSpace a.2.2))

private theorem continuous_reunit (k m : ℕ) : Continuous (reunit (k := k) (m := m)) := by
  apply Continuous.prodMk
  · exact continuous_pi fun i => continuous_snd.fst.smul
      (((continuous_apply i).comp continuous_fst.fst).compCM (continuous_stretchPair.comp continuous_snd.snd))
  · exact continuous_pi fun j => continuous_snd.fst.smul
      (((continuous_apply j).comp continuous_fst.snd).compCM (continuous_stretchSpace.comp continuous_snd.snd))

private theorem continuous_rescaleLimit (r q : ℝ) (hr : 0 < r) :
    Continuous (rescaleLimit r q hr) := by
  unfold rescaleLimit
  let e : C(OrderedTimes × (Plane × Plane), OrderedTimes × (Plane × Plane)) :=
    ⟨fun z => (⟨(r * z.1.1.1, r * z.1.1.2), mul_lt_mul_of_pos_left z.1.2 hr⟩,
      (Real.sqrt (r * q) • z.2.1, Real.sqrt (r * q) • z.2.2)), by fun_prop⟩
  let f : C(ℝ × Plane, ℝ × Plane) :=
    ⟨fun z => (r * z.1, Real.sqrt (r * q) • z.2), by fun_prop⟩
  change Continuous (fun z : Landscape × LimitHeight => (q⁻¹ • z.1.comp e, q⁻¹ • z.2.comp f))
  have h₁ : Continuous (fun z : Landscape × LimitHeight => z.1.comp e) :=
    (ContinuousMap.continuous_precomp e).comp continuous_fst
  have h₂ : Continuous (fun z : Landscape × LimitHeight => z.2.comp f) :=
    (ContinuousMap.continuous_precomp f).comp continuous_snd
  exact (h₁.const_smul q⁻¹).prodMk (h₂.const_smul q⁻¹)

private def changeTime (B : StationaryScale η Cw) (r : ℝ) : StationaryScale η Cw :=
  { B with T := r * B.T }

private theorem reunit_div (u A₀ A : ℝ) (hA₀ : A₀ ≠ 0) :
    (A / A₀)⁻¹ * (u / A₀) = u / A := by
  rw [inv_div, div_mul_div_comm, mul_comm A A₀, mul_div_mul_left _ _ hA₀]

theorem rescale_strong_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Landscape × LimitHeight}
    {S : ℕ → StationaryScale η Cw} (hS : StrongLimitAlong P Z S)
    (hG : HasUniformGrowthBounds η Cw δ cStar G) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hRatio : Tendsto (fun n => (S n).size η (r * (S n).T) / (S n).size η (S n).T) atTop (𝓝 q)) :
    IsStrongLimit η Cw P (fun ω => rescaleLimit r q hr (Z ω)) := by
  let V := fun n => changeTime (S n) r
  refine ⟨V, ⟨time_mul_tendsto hS.1 hr, side_scaled_tendsto hS.1 hG hr⟩,
    (continuous_rescaleLimit r q hr).measurable.comp hS.2.1, ?_⟩
  intro k m times ht
  let : BorelSpace (Fin k → KernelSlice) := Pi.borelSpace
  let : BorelSpace (Fin m → Height) := Pi.borelSpace
  let d := fun n => (S n).size η (r * (S n).T) / (S n).size η (S n).T
  let b := fun n => Real.sqrt (r * d n)
  have ha : Tendsto (fun n => ((d n)⁻¹, b n)) atTop (𝓝 (q⁻¹, Real.sqrt (r * q))) :=
    (hRatio.inv₀ hq.ne').prodMk_nhds (Real.continuous_sqrt.continuousAt.tendsto.comp
      (hRatio.const_mul r))
  have hd := (distribution_with_parameter (hS.2.2 k m (stretchTime r hr ∘ times)
    (fun j => r * ht j)) ha).continuous_comp (continuous_reunit k m)
  have hmeas (n : ℕ) : AEMeasurable
      (fun ω => ((fun i => (V n).continuousSlice η (times i) ω), fun j => (V n).heightSlice (ht j) ω))
      (V n).P :=
    (AEMeasurable.of_eval fun i => (KPZ.fixedTimes_measurable_continuousSlice (V n).toKernelScale
      (times i)).aemeasurable).prodMk
      (AEMeasurable.of_eval fun j => height_slice_aemeasurable (V n) (ht j))
  refine distribution_eventually_congr (hd.congr (fun _ => EventuallyEq.rfl)
    (ae_of_all _ fun ω => ?_)) hmeas ?_
  · change reunit (((fun i => kernelSlice (Z ω).1 (stretchTime r hr (times i))),
      fun j => limitHeightSlice (Z ω).2 (r * ht j)), (q⁻¹, Real.sqrt (r * q))) = _
    apply Prod.ext
    · funext i
      ext x
      simp only [reunit, kernelSlice, rescaleLimit, ContinuousMap.comp_apply, ContinuousMap.smul_apply,
        stretchPair, ContinuousMap.coe_mk, stretchTime]
    · funext j
      ext x
      simp only [reunit, limitHeightSlice, rescaleLimit, ContinuousMap.comp_apply, ContinuousMap.smul_apply,
        stretchSpace, ContinuousMap.coe_mk]
  · have hguard : ∀ᶠ n in atTop, ∀ i, 2 ≤ (V n).T * ((times i).1.2 - (times i).1.1) := by
      rw [eventually_all]
      intro i
      exact ((time_mul_tendsto hS.1 hr).atTop_mul_const
        (sub_pos.mpr (times i).2)).eventually_ge_atTop 2
    filter_upwards [hS.1.1.eventually_ge_atTop 2, hguard] with n hn hng
    have hrad : (V n).radius η = b n * (S n).radius η := by
      have hh := radius_ratio (η := η) (S n).toKernelScale hr (by linarith : 0 < (S n).T)
      exact (div_eq_iff (radius_pos (η := η) (S n).toKernelScale (by linarith)).ne').mp hh
    have hh j := KPZ.stationaryScale_heightSlice_apply_ae (S n) (r * ht j)
    have hv j := KPZ.stationaryScale_heightSlice_apply_ae (V n) (ht j)
    have hA₀ := (size_pos (η := η) (S n).toKernelScale (S n).T).ne'
    filter_upwards [eventually_all.2 hh, eventually_all.2 hv] with ω hω hvω
    change (S n).Ω at ω
    apply Prod.ext
    · funext i
      ext z
      let st := times i
      have hd' : (V n).T * (st.1.2 - st.1.1) =
          (S n).T * ((stretchTime r hr st).1.2 - (stretchTime r hr st).1.1) := by
        change (r * (S n).T) * (st.1.2 - st.1.1) = (S n).T * (r * st.1.2 - r * st.1.1)
        ring
      have hg := hng i
      change 2 ≤ (V n).T * (st.1.2 - st.1.1) at hg
      have hg' := hd' ▸ hg
      simp only [Function.comp_def, reunit, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
        stretchPair, ContinuousMap.coe_mk, smul_eq_mul]
      change (d n)⁻¹ * (S n).continuousSlice η (stretchTime r hr st) ω
        (b n • z.1, b n • z.2) = (V n).continuousSlice η st ω z
      have h₁ := KPZ.fixedTimes_continuousSlice_apply (η := η) (S n).toKernelScale _ hg' ω (b n •
        z.1) (b n • z.2)
      have h₂ := KPZ.fixedTimes_continuousSlice_apply (η := η) (V n).toKernelScale _ hg ω z.1 z.2
      refine (congrArg ((d n)⁻¹ * ·) h₁).trans (_root_.Eq.trans ?_ h₂.symm)
      unfold KernelScale.landscape
      rw [hrad, hd']
      simp only [smul_smul, stretchTime]
      have ht' (u : ℝ) : (V n).T * u = (S n).T * (r * u) := by
        change (r * (S n).T) * u = _
        ring
      rw [ht', ht', mul_comm (b n) ((S n).radius η)]
      exact reunit_div _ _ _ hA₀
    · funext j
      ext x
      simp only [Function.comp_def, reunit, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
        stretchSpace, ContinuousMap.coe_mk, smul_eq_mul]
      change (d n)⁻¹ * (S n).heightSlice (r * ht j) ω (b n • x) = (V n).heightSlice (ht j) ω x
      have ht' : (V n).T * ht j = (S n).T * (r * ht j) := by
        change (r * (S n).T) * ht j = _
        ring
      rw [hω j, hvω j, hrad, ht', smul_smul, mul_comm (b n) ((S n).radius η)]
      exact reunit_div _ _ _ hA₀

end KPZ.Units
