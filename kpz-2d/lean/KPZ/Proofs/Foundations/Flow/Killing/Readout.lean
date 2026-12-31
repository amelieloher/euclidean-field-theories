module

public import KPZ.Proofs.Foundations.Flow.Killing.Endpoint
public import KPZ.Proofs.Foundations.Flow.Killing.PathTest
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.Interpolation.Mass
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Sec08.MomentKernels.Potential

/-!
# Reading masses and the time-integrated pairing from the flow

The exponential of the value is the unnormalized mass
(the proof of Lemma 5.2). The ratio in the path-space killing is the
pairing of the normalized endpoint law at almost every time and sample.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Killing

variable {l : ℝ≥0∞} {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ}

private theorem readout_map [IsProbabilityMeasure P] (hMass : FlowMass.Stmt) (hBasic : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {S t : ℝ} (ht : 0 < t) (htS : t < S)
    {h : Height} (hh : IsPeriodic l h) :
    let m := fun ω => maximiser (S-t) (flow η d v ξ 0 t h ω) 0
    ∀ᵐ ω ∂P, IsProbabilityMeasure (m ω) ∧
      (((initialBridge S h).withDensity fun X => ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω)).map
        (fun X => X t)) = ENNReal.ofReal (Real.exp (valueAlong η d v ξ S t h 0 ω)) • m ω := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hper := (hBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.le).2.2.1
  filter_upwards [hper, weighted_endpoint (η := η) hMass hd hv hdl hlt hξ ht htS hh]
    with ω hω hId
  exact ⟨initialMaximiser_probability (sub_pos.mpr htS) hl hlt (hω h hh).1, hId⟩

private theorem fixed_weight_measurable (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsWhiteNoise l ξ P) (t : ℝ) (ω : Ω) :
    Measurable (fun X => weight η d v ξ (Icc 0 t) X ω) := by
  let W (p : (ℝ × Path) × Ω) := weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2
  have hw : Measurable W :=
    measurable_weight_endTime (η := η) hd hv hl hξ.measurable_uncurry 0
  change Measurable (W ∘ fun X => ((t, X), ω))
  exact hw.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)

private theorem pairing_at [IsProbabilityMeasure P] (hMass : FlowMass.Stmt) (hBasic : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {S t : ℝ} (ht : 0 < t) (htS : t < S)
    {h : Height} (hh : IsPeriodic l h) :
    let μ := initialBridge S h
    let m := fun ω => maximiser (S-t) (flow η d v ξ 0 t h ω) 0
    ∀ᵐ ω ∂P, pairAt η d v ξ t μ μ ω / massAt η d v ξ t μ ω ^ 2 =
      pairing η d v l (m ω) (m ω) := by
  let μ := initialBridge S h
  let Y := fun ω => valueAlong η d v ξ S t h 0 ω
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let := initialBridge_probability (ht.trans htS) hl hlt hh
  have hc : Measurable (torusPotential η d v l) :=
    (moments_continuous_periodized_pairPotential (v := v) η hd hl).measurable
  filter_upwards [readout_map (η := η) hMass hBasic hd hv hdl hlt hξ ht htS hh] with ω hω
  let := hω.1
  have hw' := fixed_weight_measurable (η := η) hd hv hl hξ.toIsWhiteNoise t ω
  have hm := (endpoint_mass_and_test (n := 0) μ (Real.exp_pos (Y ω)) hw' hω.2).1
  have hp := endpoint_pair μ (Real.exp_pos (Y ω)).le hw' hω.2 hc
  change pairAt η d v ξ t μ μ ω / massAt η d v ξ t μ ω ^ 2 = _
  rw [hm, hp, mul_div_cancel_left₀ _ (pow_ne_zero _ (Real.exp_ne_zero _))]

private theorem pairing_measure (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {S : ℝ} (h : Height) :
    let U (p : ℝ × Ω) := flow η d v ξ 0 (max p.1 0) h p.2
    Measurable (fun p : ℝ × Ω => pairing η d v l
      (maximiser (S-p.1) (U p) 0) (maximiser (S-p.1) (U p) 0)) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let q (r : ℝ) : Ici (0 : ℝ) := ⟨max r 0, le_max_right _ _⟩
  have hq : Measurable q := (measurable_id.max measurable_const).subtype_mk
  let G (p : ℝ × Ω) := (((q p.1, h), p.2) : (Ici (0 : ℝ) × Height) × Ω)
  have hG : Measurable G :=
    ((hq.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
  let U (p : ℝ × Ω) := flow η d v ξ 0 (q p.1) h p.2
  let u (p : (Ici (0 : ℝ) × Height) × Ω) := flow η d v ξ 0 p.1.1 p.1.2 p.2
  have hu : Measurable u := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).2.2
  have hU : Measurable U := hu.comp hG
  let F (p : ℝ × Ω) := ((S-p.1, U p), ((0 : Plane), (0 : Plane)))
  have hF : Measurable F := ((measurable_fst.const_sub S).prodMk hU).prodMk measurable_const
  let e (p : (ℝ × Height) × (Plane × Plane)) := pairing η d v l
    (maximiser p.1.1 p.1.2 p.2.1) (maximiser p.1.1 p.1.2 p.2.2)
  have he : Measurable e := maximiserMeasurable.2.2.1 η d v l hd hl
  change Measurable (e ∘ F)
  exact he.comp hF

private theorem pairing_time [IsProbabilityMeasure P] (hMass : FlowMass.Stmt) (hBasic : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {S T : ℝ} (hT : 0 < T) (hTS : T < S)
    {h : Height} (hh : IsPeriodic l h) :
    let μ := initialBridge S h
    let m := fun t ω => maximiser (S-t) (flow η d v ξ 0 t h ω) 0
    ∀ᵐ ω ∂P, (∫ t in (0 : ℝ)..T, pairAt η d v ξ t μ μ ω / massAt η d v ξ t μ ω ^ 2) =
      ∫ t in (0 : ℝ)..T, pairing η d v l (m t ω) (m t ω) := by
  let μ := initialBridge S h
  let m := fun t ω => maximiser (S-t) (flow η d v ξ 0 t h ω) 0
  let Q := fun t ω => pairing η d v l (m t ω) (m t ω)
  let J := fun t ω => pairAt η d v ξ t μ μ ω / massAt η d v ξ t μ ω ^ 2
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let := initialBridge_probability (hT.trans hTS) hl hlt hh
  have hc : Measurable (torusPotential η d v l) :=
    (moments_continuous_periodized_pairPotential (v := v) η hd hl).measurable
  let W (p : (ℝ × Path) × Ω) := weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2
  have hw : Measurable W :=
    measurable_weight_endTime (η := η) hd hv hl hξ.toIsWhiteNoise.measurable_uncurry 0
  have hJ : Measurable (fun p : ℝ × Ω => J p.1 p.2) :=
    (InterpolationProof.measurable_pair μ μ hw hc).div ((InterpolationProof.measurable_mass μ hw).pow_const 2)
  let R : Measure ℝ := volume.restrict (Ioc 0 T)
  let Q' (p : ℝ × Ω) :=
    let U := flow η d v ξ 0 (max p.1 0) h p.2
    pairing η d v l (maximiser (S-p.1) U 0) (maximiser (S-p.1) U 0)
  have hQ' : Measurable Q' := pairing_measure (η := η) hd hv hdl hξ.toIsWhiteNoise (S := S) h
  have hQeq (t : ℝ) (ht : 0 ≤ t) (ω : Ω) : Q' (t, ω) = Q t ω := by
    dsimp only [Q', Q, m]
    rw [max_eq_left ht]
  have hMe : MeasurableSet {p : ℝ × Ω | J p.1 p.2 = Q' p} := measurableSet_eq_fun hJ hQ'
  have hB : ∀ᵐ ω ∂P, ∀ᵐ t ∂R, J t ω = Q' (t, ω) := by
    apply (Measure.ae_ae_comm (p := fun t ω => J t ω = Q' (t, ω)) hMe).1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    filter_upwards [pairing_at (η := η) hMass hBasic hd hv hdl hlt hξ ht.1
      (ht.2.trans_lt hTS) hh] with ω hω
    exact hω.trans (hQeq t ht.1.le ω).symm
  have hC : ∀ᵐ ω ∂P, (∫ t in (0 : ℝ)..T, J t ω) = ∫ t in (0 : ℝ)..T, Q t ω := by
    filter_upwards [hB] with ω hω
    simp only [intervalIntegral.integral_of_le hT.le]
    apply integral_congr_ae
    filter_upwards [hω, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hωt ht
    exact hωt.trans (hQeq t ht.1.le ω)
  exact hC

public theorem flow_readout [IsProbabilityMeasure P] (hMass : FlowMass.Stmt) (hBasic : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {S T : ℝ} (hT : 0 < T) (hTS : T < S)
    {h : Height} (hh : IsPeriodic l h) {f : (Fin n → Plane) → ℝ} (hf : Measurable f) :
    let μ := initialBridge S h
    let m := fun t ω => maximiser (S-t) (flow η d v ξ 0 t h ω) 0
    let Y := fun ω => valueAlong η d v ξ S T h 0 ω
    let I := fun ω => ∫ t in (0 : ℝ)..T, pairing η d v l (m t ω) (m t ω)
    ∀ᵐ ω ∂P, massAt η d v ξ T μ ω = Real.exp (Y ω) ∧
      (∀ a : ℝ, killing η d v ξ (fun _ : Fin 1 => μ) (fun _ => a) T ω = Real.exp (-(a * I ω))) ∧
      testAt η d v ξ T (Measure.pi fun _ : Fin n => μ) (tailTest η d v l T f T) ω =
        Real.exp (n * Y ω) * ∫ X, f X ∂Measure.pi (fun _ : Fin n => m T ω) := by
  let μ := initialBridge S h
  let m := fun t ω => maximiser (S-t) (flow η d v ξ 0 t h ω) 0
  let Y := fun t ω => valueAlong η d v ξ S t h 0 ω
  let Q := fun t ω => pairing η d v l (m t ω) (m t ω)
  let J := fun t ω => pairAt η d v ξ t μ μ ω / massAt η d v ξ t μ ω ^ 2
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let := initialBridge_probability (hT.trans hTS) hl hlt hh
  have hmap := readout_map (η := η) hMass hBasic hd hv hdl hlt hξ hT hTS hh
  have hC := pairing_time (η := η) hMass hBasic hd hv hdl hlt hξ hT hTS hh
  filter_upwards [hmap, hC] with ω hω hId
  let := hω.1
  have hw' := fixed_weight_measurable (η := η) hd hv hl hξ.toIsWhiteNoise T ω
  obtain ⟨hmt, htest⟩ := endpoint_mass_and_test (n := n) μ (Real.exp_pos (Y T ω)) hw' hω.2
  refine ⟨hmt, ?_, ?_⟩
  · intro a
    change Real.exp (-∑ i : Fin 1, a * ∫ r in (0 : ℝ)..T, J r ω) =
      Real.exp (-(a * ∫ r in (0 : ℝ)..T, Q r ω))
    rw [Fin.sum_univ_one, hId]
  · have he : tailTest η d v l T f T = fun X => f (fun i => X i T) := by
      funext X
      simp only [tailTest, intervalIntegral.integral_same, Real.exp_zero, mul_one]
    rw [he, htest f hf, ← Real.exp_nat_mul]

end KPZ.Foundations.Killing
