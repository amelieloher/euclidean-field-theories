module

public import KPZ.Statements.Foundations.FlowMass
public import KPZ.Statements.Foundations.Kernel
public import KPZ.Defs.PathFunctionals
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Weighted endpoint laws for the value along the flow

The density and its mass in the proof of Lemma 5.2 are represented by a tilted
bridge law. This section identifies its weighted pushforward at the active endpoint.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Value

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

@[expose] def endpointBridge (S : ℝ) (h : Height) (x : Plane) : Measure Path :=
  (maximiser S h x).bind ((bridgeKernel 0 S).comap (fun z : Plane => (z, x))
    measurable_prodMk_right)

theorem periodicMaximiser_probability {S : ℝ} (hS : 0 < S) {h : Height}
    (hl : 0 < l) (hlt : l < ⊤) (hh : IsPeriodic l h) (x : Plane) :
    IsProbabilityMeasure (maximiser S h x) :=
  (smoothedHeightCalculus h (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh) S hS).1 x

theorem endpointBridge_probability {S : ℝ} (hS : 0 < S) {h : Height}
    (hl : 0 < l) (hlt : l < ⊤) (hh : IsPeriodic l h) (x : Plane) :
    IsProbabilityMeasure (endpointBridge S h x) := by
  let := periodicMaximiser_probability hS hl hlt hh x
  constructor
  rw [endpointBridge, Measure.bind_apply MeasurableSet.univ]
  · simp
  · exact Kernel.aemeasurable _

private theorem lintegral_endpointBridge (S : ℝ) (h : Height) (x : Plane)
    {f : Path → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X, f X ∂endpointBridge S h x =
      ∫⁻ z, ∫⁻ X, f X ∂bridge 0 S z x ∂maximiser S h x := by
  rw [endpointBridge, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  simp only [Kernel.comap_apply, Measurability.bridgeKernel_apply]

theorem measurable_valueWeight (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsWhiteNoise l ξ P) (t : ℝ) (ω : Ω) :
    Measurable (fun X : Path => weight η d v ξ (Icc 0 t) X ω) :=
  Measurability.measurable_weight_path η hd hv hl hξ.measurable_uncurry
    measurableSet_Icc (Metric.isBounded_Icc 0 t) ω

theorem weightedEndpoint (hMass : FlowMass.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) [IsProbabilityMeasure P]
    (hξ : IsRegularWhiteNoise l ξ P) {S t : ℝ} (ht : 0 < t) (htS : t < S)
    {h : Height} (hh : IsPeriodic l h) (x : Plane) :
    ∀ᵐ ω ∂P,
      ((endpointBridge S h x).withDensity
        (fun X => ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω))).map (fun X => X t) =
      ENNReal.ofReal (Real.exp (valueAlong η d v ξ S t h x ω)) •
        maximiser (S - t) (flow η d v ξ 0 t h ω) x := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hs : t + (S - t) = S := by ring
  have hr : t - 0 + (S - t) = S := by ring
  filter_upwards [hMass η d v l hd hv hdl hlt Ω P ξ hξ 0 t (S - t) ht (sub_pos.mpr htS) x]
    with ω hω
  have hm := measurable_valueWeight (η := η) hd hv hl hξ.toIsWhiteNoise t ω
  have he := ContinuousMap.measurable_eval (X := ℝ) (Y := Plane) t
  ext A hA
  let f : Plane → ℝ≥0∞ := A.indicator (1 : Plane → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hA
  have hId := hω h hh f hf
  rw [hs, hr] at hId
  change ENNReal.ofReal (Real.exp (valueAlong η d v ξ S t h x ω)) *
    (∫⁻ z, f z ∂maximiser (S - t) (flow η d v ξ 0 t h ω) x) = _ at hId
  rw [Measure.map_apply he hA, Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hA,
    hId, ← lintegral_endpointBridge S h x (f := fun X => f (X t) * ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω))
      ((hf.comp he).mul (ENNReal.measurable_ofReal.comp hm)),
    withDensity_apply _ (he hA), ← lintegral_indicator (he hA)]
  apply lintegral_congr
  intro X
  by_cases hx : X t ∈ A <;> simp [hx, f]

theorem endpointIntegral {t : ℝ} {μ : Measure Path} {m : Measure Plane} {W : Path → ℝ}
    (hW : Measurable W) (hWp : ∀ X, 0 ≤ W X) {M : ℝ} (hM : 0 ≤ M)
    (hmap : (μ.withDensity fun X => ENNReal.ofReal (W X)).map (fun X => X t) =
      ENNReal.ofReal M • m) {f : Plane → ℝ} (hf : Measurable f) :
    ∫ X, f (X t) * W X ∂μ = M * ∫ z, f z ∂m := by
  have he : Measurable (fun X : Path => X t) := ContinuousMap.measurable_eval t
  calc
    _ = ∫ X, f (X t) ∂(μ.withDensity fun X => ENNReal.ofReal (W X)) := by
      rw [integral_withDensity_eq_integral_toReal_smul (μ := μ)
        (f := fun X => ENNReal.ofReal (W X)) (ENNReal.measurable_ofReal.comp hW)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hWp _), smul_eq_mul, mul_comm]
    _ = ∫ z, f z ∂((μ.withDensity fun X => ENNReal.ofReal (W X)).map (fun X => X t)) :=
      (integral_map he.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hM, smul_eq_mul]

theorem endpointPair {t : ℝ} {μ μ' : Measure Path} {m m' : Measure Plane}
    {W : Path → ℝ} (hW : Measurable W) (hWp : ∀ X, 0 ≤ W X)
    {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hmap : (μ.withDensity fun X => ENNReal.ofReal (W X)).map (fun X => X t) =
      ENNReal.ofReal M • m)
    (hmap' : (μ'.withDensity fun X => ENNReal.ofReal (W X)).map (fun X => X t) =
      ENNReal.ofReal M' • m') {w : Plane → ℝ} (hw : Measurable w) [SFinite m'] :
    ∫ X, ∫ X', w (X t - X' t) * (W X * W X') ∂μ' ∂μ =
      M * M' * ∫ z, ∫ z', w (z - z') ∂m' ∂m := by
  have inner (X : Path) :
      ∫ X', w (X t - X' t) * (W X * W X') ∂μ' =
        (M' * ∫ z', w (X t - z') ∂m') * W X := by
    simp_rw [show ∀ X', w (X t - X' t) * (W X * W X') = (w (X t - X' t) * W X') * W X
      from fun X' => by ring]
    rw [integral_mul_const, endpointIntegral hW hWp hM' hmap'
      (f := fun z => w (X t - z)) (hw.comp (measurable_const.sub measurable_id))]
  have hf : Measurable (fun z => ∫ z', w (z - z') ∂m') := by
    have hm : Measurable (fun p : Plane × Plane => w (p.1 - p.2)) :=
      hw.comp (measurable_fst.sub measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := m')).measurable
  simp_rw [inner]
  rw [endpointIntegral hW hWp hM hmap (f := fun z => M' * ∫ z', w (z - z') ∂m') (hf.const_mul M'), integral_const_mul, mul_assoc]

end KPZ.Foundations.Value
