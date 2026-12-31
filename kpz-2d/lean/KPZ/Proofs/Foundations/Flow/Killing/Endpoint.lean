module

public import KPZ.Statements.Foundations.FlowMass
public import KPZ.Defs.PathFunctionals
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Weighted endpoints of the deterministic bridge mixture

Equation (8.4) identifies the endpoint law with the maximiser times the
partition-function ratio (the proof of Lemma 5.2). Taking products gives
the endpoint readout of the interpolation test.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Killing

variable {l : ℝ≥0∞} {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

@[expose] public noncomputable def initialBridge (S : ℝ) (h : Height) : Measure Path :=
  (maximiser S h 0).bind ((bridgeKernel 0 S).comap (fun z : Plane => (z, 0))
    measurable_prodMk_right)

public theorem initialMaximiser_probability {S : ℝ} (hS : 0 < S) {h : Height}
    (hl : 0 < l) (hlt : l < ⊤) (hh : IsPeriodic l h) :
    IsProbabilityMeasure (maximiser S h 0) :=
  (smoothedHeightCalculus h (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh) S hS).1 0

public theorem initialBridge_probability {S : ℝ} (hS : 0 < S) {h : Height}
    (hl : 0 < l) (hlt : l < ⊤) (hh : IsPeriodic l h) :
    IsProbabilityMeasure (initialBridge S h) := by
  let := initialMaximiser_probability hS hl hlt hh
  constructor
  rw [initialBridge, Measure.bind_apply MeasurableSet.univ]
  · simp
  · exact Kernel.aemeasurable _

public theorem lintegral_initialBridge (S : ℝ) (h : Height)
    {f : Path → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X, f X ∂initialBridge S h =
      ∫⁻ z, ∫⁻ X, f X ∂bridge 0 S z 0 ∂maximiser S h 0 := by
  rw [initialBridge, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  simp only [Kernel.comap_apply, Measurability.bridgeKernel_apply]

public theorem weighted_endpoint [IsProbabilityMeasure P] (hMass : FlowMass.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {S t : ℝ} (ht : 0 < t) (htS : t < S)
    {h : Height} (hh : IsPeriodic l h) :
    ∀ᵐ ω ∂P,
      ((initialBridge S h).withDensity
        (fun X => ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω))).map (fun X => X t) =
      ENNReal.ofReal (Real.exp (valueAlong η d v ξ S t h 0 ω)) •
        maximiser (S-t) (flow η d v ξ 0 t h ω) 0 := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hs : t + (S - t) = S := by ring
  have hr : t - 0 + (S - t) = S := by ring
  filter_upwards [hMass η d v l hd hv hdl hlt Ω P ξ hξ 0 t (S - t) ht (sub_pos.mpr htS) 0]
    with ω hω
  let W (p : (ℝ × Path) × Ω) := weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2
  have hw : Measurable W :=
    measurable_weight_endTime (η := η) hd hv hl hξ.toIsWhiteNoise.measurable_uncurry 0
  have hm : Measurable (fun X : Path => weight η d v ξ (Icc 0 t) X ω) := by
    change Measurable (W ∘ fun X => ((t, X), ω))
    exact hw.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have he := ContinuousMap.measurable_eval (X := ℝ) (Y := Plane) t
  ext A hA
  let f : Plane → ℝ≥0∞ := A.indicator (1 : Plane → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hA
  have hId := hω h hh f hf
  rw [hs, hr] at hId
  change ENNReal.ofReal (Real.exp (valueAlong η d v ξ S t h 0 ω)) *
    (∫⁻ z, f z ∂maximiser (S - t) (flow η d v ξ 0 t h ω) 0) = _ at hId
  rw [Measure.map_apply he hA, Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hA,
    hId, ← lintegral_initialBridge S h
      (f := fun X => f (X t) * ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω))
      ((hf.comp he).mul hm.ennreal_ofReal), withDensity_apply _ (he hA), ← lintegral_indicator (he hA)]
  apply lintegral_congr
  intro X
  by_cases hx : X t ∈ A <;> simp [hx, f]

omit [MeasurableSpace Ω] in
private theorem pi_smul_const {E : Type*} [MeasurableSpace E] {n : ℕ}
    (m : Measure E) [IsFiniteMeasure m] (a : ℝ≥0∞) (ha : a ≠ ⊤) :
    Measure.pi (fun _ : Fin n => a • m) = a ^ n • Measure.pi (fun _ : Fin n => m) := by
  let := Measure.smul_finite m ha
  apply Measure.pi_eq
  intro A hA
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

omit [MeasurableSpace Ω] in
public theorem endpoint_mass_and_test {n : ℕ} (μ : Measure Path) [IsFiniteMeasure μ]
    {t : ℝ} {ω : Ω} {m : Measure Plane} [IsProbabilityMeasure m] {M : ℝ} (hM : 0 < M)
    (hw : Measurable (fun X : Path => weight η d v ξ (Icc 0 t) X ω))
    (hmap : (μ.withDensity fun X => ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω)).map
      (fun X => X t) = ENNReal.ofReal M • m) :
    massAt η d v ξ t μ ω = M ∧
      ∀ f : (Fin n → Plane) → ℝ, Measurable f →
        testAt η d v ξ t (Measure.pi fun _ : Fin n => μ) (fun X => f (fun i => X i t)) ω =
          M ^ n * ∫ Y, f Y ∂Measure.pi (fun _ : Fin n => m) := by
  let W (X : Path) := ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω)
  let μ' := μ.withDensity W
  let E (X : Path) := X t
  have hE : Measurable E := ContinuousMap.measurable_eval t
  have huniv : μ' univ = ENNReal.ofReal M := by
    have hu := congrArg (fun m' : Measure Plane => m' univ) hmap
    change μ'.map E univ = _ at hu
    simpa only [Measure.map_apply hE MeasurableSet.univ, preimage_univ, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one] using hu
  let : IsFiniteMeasure μ' := ⟨huniv ▸ ENNReal.ofReal_lt_top⟩
  have hW (X : Path) : 0 ≤ weight η d v ξ (Icc 0 t) X ω := Real.exp_nonneg _
  have hmass : massAt η d v ξ t μ ω = M := by
    have he : (∫⁻ X, W X ∂μ) = ENNReal.ofReal M := by
      simpa only [μ', withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using huniv
    rw [massAt, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hW) hw.aestronglyMeasurable,
      he, ENNReal.toReal_ofReal hM.le]
  refine ⟨hmass, ?_⟩
  intro f hf
  let e (X : Fin n → Path) := fun i => E (X i)
  have he : Measurable e := Measurable.of_eval fun i => hE.comp (measurable_pi_apply i)
  have hp : (Measure.pi fun _ : Fin n => μ').map e =
      Measure.pi (fun _ : Fin n => ENNReal.ofReal M • m) := by
    change (Measure.pi fun _ : Fin n => μ').map (fun X i => E (X i)) = _
    rw [Measure.pi_map_pi (fun _ => hE.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ => hmap)
  have hD : Measurable (fun X : Fin n → Path => ∏ i, W (X i)) :=
    Finset.measurable_prod _ fun i _ => hw.ennreal_ofReal.comp (measurable_pi_apply i)
  have hi : (∫ X, f (e X) ∂Measure.pi (fun _ : Fin n => μ')) =
      testAt η d v ξ t (Measure.pi fun _ : Fin n => μ) (fun X => f (fun i => X i t)) ω := by
    rw [show (Measure.pi fun _ : Fin n => μ') =
        (Measure.pi fun _ : Fin n => μ).withDensity (fun X => ∏ i, W (X i)) from
      LocalTest.pi_withDensity _ _ (fun _ => hw.ennreal_ofReal),
      integral_withDensity_eq_integral_toReal_smul hD
        (ae_of_all _ fun _ => (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top).lt_top)]
    simp only [testAt, ENNReal.toReal_prod, W, ENNReal.toReal_ofReal (hW _), smul_eq_mul, e, E]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [← hi, ← integral_map he.aemeasurable hf.aestronglyMeasurable, hp,
    pi_smul_const m _ ENNReal.ofReal_ne_top, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hM.le, smul_eq_mul]

omit [MeasurableSpace Ω] in
public theorem endpoint_pair (μ : Measure Path) {t : ℝ} {ω : Ω}
    {m : Measure Plane} [IsFiniteMeasure m] {M : ℝ} (hM : 0 ≤ M)
    (hw : Measurable (fun X : Path => weight η d v ξ (Icc 0 t) X ω))
    (hmap : (μ.withDensity fun X => ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω)).map
      (fun X => X t) = ENNReal.ofReal M • m)
    (hc : Measurable (torusPotential η d v l)) :
    pairAt η d v ξ t μ μ ω = M ^ 2 * pairing η d v l m m := by
  let W (X : Path) := weight η d v ξ (Icc 0 t) X ω
  let E (X : Path) := X t
  let c := torusPotential η d v l
  have he : Measurable E := ContinuousMap.measurable_eval t
  have hW (X : Path) : 0 ≤ W X := Real.exp_nonneg _
  have hpush {f : Plane → ℝ} (hf : Measurable f) :
      ∫ X, f (E X) * W X ∂μ = M * ∫ z, f z ∂m := by
    calc
      _ = ∫ X, f (E X) ∂(μ.withDensity fun X => ENNReal.ofReal (W X)) := by
        rw [integral_withDensity_eq_integral_toReal_smul (μ := μ) hw.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        exact ae_of_all _ fun X => by
          change f (E X) * W X = (ENNReal.ofReal (W X)).toReal * f (E X)
          rw [ENNReal.toReal_ofReal (hW X), mul_comm]
      _ = ∫ z, f z ∂((μ.withDensity fun X => ENNReal.ofReal (W X)).map E) :=
        (integral_map he.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hM, smul_eq_mul]
  have hin (X : Path) :
      ∫ X', c (E X - E X') * (W X * W X') ∂μ =
        (M * ∫ y, c (E X - y) ∂m) * W X := by
    simp_rw [show ∀ X', c (E X - E X') * (W X * W X') = (c (E X - E X') * W X') * W X
      from fun X' => by ring]
    rw [integral_mul_const, hpush (f := fun z => c (E X - z))
      (hc.comp (measurable_const.sub measurable_id))]
  have hf : Measurable (fun z => ∫ z', c (z - z') ∂m) := by
    have hm : Measurable (fun p : Plane × Plane => c (p.1 - p.2)) :=
      hc.comp (measurable_fst.sub measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := m)).measurable
  change (∫ X, ∫ X', c (E X - E X') * (W X * W X') ∂μ ∂μ) =
    M ^ 2 * ∫ z, ∫ z', c (z - z') ∂m ∂m
  simp_rw [hin]
  rw [hpush (f := fun z => M * ∫ z', c (z - z') ∂m) (hf.const_mul M), integral_const_mul,
    pow_two, mul_assoc]

end KPZ.Foundations.Killing
