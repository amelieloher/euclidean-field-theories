module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.ProcessMoments
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Average

/-!
# Integrated height and tangent equations on a compact ball

The integrated equation for the height retains the noise increment. In the
equation for the tangent direction the noise has cancelled, and the initial
trace extends the drift integral to time zero.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

namespace KPZ.HelfferSjostrand.Equation

open Foundations Foundations.FlowExistence

attribute [local instance] secondCountable_spatialJets

/-- The two continuous coordinates of the height and tangent variation on the closed ball of
radius `l`. -/
public abbrev CompactPair (l : ℝ≥0∞) := C(Representatives l, ℝ) × C(Representatives l, ℝ)

private noncomputable def ratioOfJets {l : ℝ≥0∞} (J : PairJets l) : C(Representatives l, ℝ) :=
  (⟨Real.exp, Real.continuous_exp⟩ : C(ℝ, ℝ)).comp (jetValue J.2 - jetValue J.1)

private theorem continuous_ratioOfJets {l : ℝ≥0∞} : Continuous (ratioOfJets (l := l)) :=
  (ContinuousMap.continuous_postcomp _).comp
    ((continuous_jetValue.comp continuous_snd).sub (continuous_jetValue.comp continuous_fst))

/-- The state consists of the height and the variation in its initial direction. -/
@[expose] public noncomputable def stateOn {l : ℝ≥0∞} (M c : ℝ) (J : PairJets l) :
    CompactPair l :=
  (jetValue J.1, clippedRatio M J - ContinuousMap.const _ c)

/-- The spatial drift in the height and tangent coordinates. -/
@[expose] public noncomputable def driftOn {l : ℝ≥0∞} (w M : ℝ) (J : PairJets l) :
    CompactPair l :=
  (driftOfJets w J.1, tangentDriftOfJets w M J)

private theorem continuous_stateOn {l : ℝ≥0∞} (M c : ℝ) :
    Continuous (stateOn (l := l) M c) :=
  (continuous_jetValue.comp continuous_fst).prodMk
    ((continuous_clippedRatio M).sub continuous_const)

public theorem continuous_driftOn {l : ℝ≥0∞} (w M : ℝ) :
    Continuous (driftOn (l := l) w M) :=
  ((continuous_driftOfJets w).comp continuous_fst).prodMk
    (continuous_tangentDriftOfJets w M)

public theorem norm_driftOn_le {l : ℝ≥0∞} (w : ℝ) {M : ℝ} (hM : 0 ≤ M) (J : PairJets l) :
    ‖driftOn w M J‖ ≤ ((1 + M) * (2 + |w|)) * (1 + ‖J‖) ^ 2 := by
  apply (norm_prod_le_iff).mpr
  constructor
  · have hJ : ‖J.1‖ ≤ ‖J‖ := norm_fst_le J
    have H := (norm_driftOfJets_le w J.1).trans
      (add_le_add (add_le_add hJ (pow_le_pow_left₀ (norm_nonneg _) hJ 2)) le_rfl)
    refine H.trans ?_
    have hb : ‖J‖ + ‖J‖ ^ 2 + |w| / 2 ≤ (2 + |w|) * (1 + ‖J‖) ^ 2 := by
      have ha : 0 ≤ |w| * (‖J‖ ^ 2 + 2 * ‖J‖) := by positivity
      nlinarith only [ha, norm_nonneg J, abs_nonneg w]
    exact hb.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hM)) (by positivity))
  · exact (norm_tangentDriftOfJets_le w hM J).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (by positivity)) (by positivity))

public theorem norm_stateOn_le {l : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M) (c : ℝ) (J : PairJets l) :
    ‖stateOn M c J‖ ≤ (1 + M + ‖c‖) * (1 + ‖J‖) := by
  have hc : ‖ContinuousMap.const (Representatives l) c‖ ≤ ‖c‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl
  apply (norm_prod_le_iff).mpr
  constructor
  · have h := (norm_jetValue_le J.1).trans (norm_fst_le J)
    have hK : 1 ≤ 1 + M + ‖c‖ :=
      (le_add_of_nonneg_right hM).trans (le_add_of_nonneg_right (norm_nonneg c))
    exact h.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) hK))
  · have H := (norm_sub_le _ _).trans (add_le_add (norm_clippedRatio_le hM J) hc)
    have hK : M + ‖c‖ ≤ 1 + M + ‖c‖ := by linarith
    exact H.trans (hK.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (norm_nonneg J))))

namespace TangentPaths

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {h : Height} {a : PeriodicHeight l}

variable (U : TangentPaths P η d v ξ h a)

/-- The height and its tangent variation `(H_t, J_{0,t} a)` on the closed ball of radius `l`. -/
@[expose] public noncomputable def state (p : ℝ × Ω) : CompactPair l :=
  stateOn (2 * ‖a‖ + 1) (‖a‖ + 1) (U.jets p)

/-- The spatial drifts of the height and tangent variation on the closed ball of radius `l`. -/
@[expose] public noncomputable def drift (p : ℝ × Ω) : CompactPair l :=
  driftOn (pairPotential η d v 0) (2 * ‖a‖ + 1) (U.jets p)

omit [IsProbabilityMeasure P] in
public theorem drift_measurable : Measurable U.drift :=
  (continuous_driftOn _ _).measurable.comp U.jets_measurable

omit [IsProbabilityMeasure P] in
public theorem state_measurable : Measurable U.state :=
  (continuous_stateOn _ _).measurable.comp U.jets_measurable

private theorem ae_clipped_eq (hTang : FlowTangent.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, clippedRatio (2 * ‖a‖ + 1) (U.jets (t, ω)) = ratioOfJets (U.jets (t, ω)) := by
  filter_upwards [U.ae_ratio_tangent hTang hd hv hdl hlt hξ t ht] with ω hw
  ext x
  have hx : ratioOfJets (U.jets (t, ω)) x = heightRatio U.H U.HShift t ω x := by
    change Real.exp (jetValue (jetsOn l (U.HShift (t, ω))) x -
      jetValue (jetsOn l (U.H (t, ω))) x) = _
    rw [jetValue_jetsOn (U.HShift_smooth _), jetValue_jetsOn (U.H_smooth _), heightRatio]
  rw [hx]
  exact clippedRatio_jetsOn (U.H_smooth _) (U.HShift_smooth _) x (hw x).2

public theorem ae_state_values (hTang : FlowTangent.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ∀ x : Representatives l, (U.state (t, ω)).1 x = flow η d v ξ 0 t h ω x ∧
      (U.state (t, ω)).2 x = (flowTangent η d v ξ 0 t h ω a).1 x := by
  filter_upwards [U.H_ae t ht, U.ae_ratio_tangent hTang hd hv hdl hlt hξ t ht] with ω he hw x
  refine ⟨(jetValue_jetsOn (U.H_smooth _) x).trans (congrArg (fun g : Height => g x) he), ?_⟩
  have hc := clippedRatio_jetsOn (U.H_smooth (t, ω)) (U.HShift_smooth (t, ω)) x (hw x).2
  change clippedRatio (2 * ‖a‖ + 1) (U.jets (t, ω)) x - (‖a‖ + 1) = _
  rw [jets, hc, ← heightRatio, (hw x).1, add_sub_cancel_right]

private theorem ae_integrable_drift (hStart : SmoothStart.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (T : ℝ) :
    ∀ᵐ ω ∂P, IntegrableOn (fun q => U.drift (q, ω)) (Icc 0 T) := by
  obtain ⟨M, hM, hMb⟩ := U.observation_moments hStart hd hv hdl hlt hξ
    (by positivity) 2
    (norm_driftOn_le (pairPotential η d v 0) (by positivity : 0 ≤ 2 * ‖a‖ + 1)) T 1
  exact ae_integrableOn_time U.drift_measurable hM (by simpa only [drift, pow_one] using hMb)

omit [IsProbabilityMeasure P] in
private theorem drift_eq_at {t : ℝ} (ω : Ω) (x : Representatives l)
    (hc : clippedRatio (2 * ‖a‖ + 1) (U.jets (t, ω)) = ratioOfJets (U.jets (t, ω))) :
    (U.drift (t, ω)).1 x = heightDrift (pairPotential η d v 0) U.H t ω x ∧
    (U.drift (t, ω)).2 x = heightRatio U.H U.HShift t ω x *
      (heightDrift (pairPotential η d v 0) U.HShift t ω x -
        heightDrift (pairPotential η d v 0) U.H t ω x) := by
  let c := pairPotential η d v 0
  have he := driftOfJets_jetsOn (U.H_smooth (t, ω)) c x
  have he' := driftOfJets_jetsOn (U.HShift_smooth (t, ω)) c x
  refine ⟨he, ?_⟩
  change clippedRatio (2 * ‖a‖ + 1) (U.jets (t, ω)) x *
    (driftOfJets c (jetsOn l (U.HShift (t, ω))) x - driftOfJets c (jetsOn l (U.H (t, ω))) x) = _
  rw [hc, he, he']
  have hr : ratioOfJets (U.jets (t, ω)) x = heightRatio U.H U.HShift t ω x := by
    change Real.exp (jetValue (jetsOn l (U.HShift (t, ω))) x -
      jetValue (jetsOn l (U.H (t, ω))) x) = _
    rw [jetValue_jetsOn (U.HShift_smooth _), jetValue_jetsOn (U.H_smooth _), heightRatio]
  rw [hr]
  rfl

/-- The state increment on a nonnegative time interval, expressed as a Bochner drift
integral and the increment of the common noise in the height coordinate. -/
public theorem ae_compact_increment (hStart : SmoothStart.Stmt) (hTang : FlowTangent.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun q => U.drift (q, ω)) volume s t ∧
      U.state (t, ω) - U.state (s, ω) =
        (∫ q in s..t, U.drift (q, ω)) +
        ((U.noise t ω - U.noise s ω).restrict (Representatives l), 0) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 t)
  let Z (z : ℝ × Ω) := clippedRatio (2 * ‖a‖ + 1) (U.jets z)
  let Z' (z : ℝ × Ω) := ratioOfJets (U.jets z)
  have hZm : Measurable Z := (continuous_clippedRatio _).measurable.comp U.jets_measurable
  have hZm' : Measurable Z' := continuous_ratioOfJets.measurable.comp U.jets_measurable
  have hclip : ∀ᵐ ω ∂P, ∀ᵐ q ∂μ, Z (q, ω) = Z' (q, ω) := by
    apply (Measure.ae_ae_comm (μ := μ) (ν := P) (p := fun q ω => Z (q, ω) = Z' (q, ω))
      (measurableSet_eq_fun hZm hZm')).mp
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := t))]
      with q hq
    exact U.ae_clipped_eq hTang hd hv hdl hlt hξ q hq.1
  filter_upwards [U.ae_integrable_drift hStart hd hv hdl hlt hξ t, hclip,
    U.ae_clipped_eq hTang hd hv hdl hlt hξ s hs,
    U.ae_clipped_eq hTang hd hv hdl hlt hξ t (hs.trans hst.le),
    U.Y.equation, ae_exp_increment U.Y U.YShift, U.trace, U.traceShift, U.noise_continuous]
    with ω hi hclip hcs hct he he' htr htr' hn
  let A (q : ℝ) (x : Representatives l) := U.H (q, ω) x - U.noise q ω x
  let B (q : ℝ) (x : Representatives l) := heightRatio U.H U.HShift q ω x
  let D₀ (q : ℝ) (x : Representatives l) := (U.drift (q, ω)).1 x
  let D₁ (q : ℝ) (x : Representatives l) := (U.drift (q, ω)).2 x
  have hv₀ (q : ℝ) (hq : q ∈ Ioc 0 t) (x : Representatives l) :
      A t x - A q x = ∫ r in q..t, D₀ r x := by
    have hEq := he q t hq.1 (hs.trans_lt hst) x
    have hInt : (∫ r in q..t, D₀ r x) =
        ∫ r in q..t, kpzDrift (pairPotential η d v 0) (U.Y.height (r, ω)) x := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hq.2] at hr
      exact driftOfJets_jetsOn (U.H_smooth (r, ω)) _ x |>.trans (by
        simp only [H, startedHeight, hq.1.trans_le hr.1, ite_true])
    rw [hInt]
    dsimp only [A, H, startedHeight]
    simp only [hs.trans_lt hst, hq.1, ite_true]
    rw [hEq]
    ring
  have hv₁ (q : ℝ) (hq : q ∈ Ioc 0 t) (x : Representatives l) :
      B t x - B q x = ∫ r in q..t, D₁ r x := by
    have hEq := he' q t hq.1 (hs.trans_lt hst) x
    have hB (r : ℝ) (hr : 0 < r) : B r x = heightRatio U.Y.height U.YShift.height r ω x := by
      simp only [B, heightRatio, H, HShift, startedHeight, hr, ite_true]
    rw [hB t (hs.trans_lt hst), hB q hq.1]
    refine hEq.trans ?_
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hq.2]
    have hsub : Ioc q t ⊆ Icc 0 t := fun _ hr => ⟨hq.1.le.trans hr.1.le, hr.2⟩
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hclip,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := q) (b := t))] with r hr hmem
    have hrpos : 0 < r := hq.1.trans hmem.1
    have h := (U.drift_eq_at ω x hr).2
    exact (by simpa only [D₁, heightRatio, heightDrift, H, HShift, startedHeight, hrpos, ite_true]
      using h.symm)
  have hti : 0 < t := hs.trans_lt hst
  have hInt : IntervalIntegrable (fun q => U.drift (q, ω)) volume s t :=
    (hi.mono_set (by rw [uIcc_of_le hst.le]; exact Icc_subset_Icc_left hs)).intervalIntegrable
  refine ⟨hInt, ?_⟩
  apply Prod.ext
  · ext x
    let L : CompactPair l →L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ x).comp (ContinuousLinearMap.fst ℝ _ _)
    have hL := L.intervalIntegral_comp_comm hInt
    have hadd : A t x - A s x = ∫ q in s..t, D₀ q x := by
      rcases hs.eq_or_lt with rfl | hs
      · have hcont : Tendsto (fun q => A q x) (𝓝[>] 0) (𝓝 (A 0 x)) := by
          have hEval := (continuous_eval_const (x : Plane)).tendsto h
          have hN : Tendsto (fun r : ℝ => U.noise r ω x) (𝓝 0) (𝓝 (U.noise 0 ω x)) :=
            (hn.comp (continuous_id.prodMk (continuous_const (y := (x : Plane))))).tendsto 0
          have hE := (hEval.comp htr).sub (hN.mono_left nhdsWithin_le_nhds)
          simp only [A, H, startedHeight, lt_irrefl, ite_false]
          exact hE.congr' (by
            filter_upwards [self_mem_nhdsWithin] with q hq
            simp only [Function.comp_def, show 0 < q from hq, ite_true])
        have hDi : IntegrableOn (fun q => D₀ q x) (Icc 0 t) := by
          change IntegrableOn (fun q => L (U.drift (q, ω))) (Icc 0 t)
          exact L.integrable_comp hi
        exact initial_increment hti hDi hcont (fun q hq => hv₀ q hq x)
      · exact hv₀ s ⟨hs, hst.le⟩ x
    change (U.state (t, ω)).1 x - (U.state (s, ω)).1 x =
      L (∫ q in s..t, U.drift (q, ω)) + (U.noise t ω x - U.noise s ω x)
    rw [← hL]
    have Ht : (U.state (t, ω)).1 x = U.H (t, ω) x := jetValue_jetsOn (U.H_smooth _) x
    have Hs : (U.state (s, ω)).1 x = U.H (s, ω) x := jetValue_jetsOn (U.H_smooth _) x
    rw [Ht, Hs]
    change _ = (∫ q in s..t, D₀ q x) + _
    rw [← hadd]
    dsimp only [A]
    ring
  · ext x
    let L : CompactPair l →L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ x).comp (ContinuousLinearMap.snd ℝ _ _)
    have hL := L.intervalIntegral_comp_comm hInt
    have hadd : B t x - B s x = ∫ q in s..t, D₁ q x := by
      rcases hs.eq_or_lt with rfl | hs
      · have hcont : Tendsto (fun q => B q x) (𝓝[>] 0) (𝓝 (B 0 x)) := by
          have hEv : Continuous (fun g : Height => g x) := continuous_eval_const (x : Plane)
          have hE := ((hEv.tendsto U.hShift).comp htr').sub ((hEv.tendsto h).comp htr)
          have hex := (Real.continuous_exp.tendsto _).comp hE
          simp only [B, heightRatio, H, HShift, startedHeight, lt_irrefl, ite_false]
          exact hex.congr' (by
            filter_upwards [self_mem_nhdsWithin] with q hq
            simp only [Function.comp_def, show 0 < q from hq, ite_true])
        have hDi : IntegrableOn (fun q => D₁ q x) (Icc 0 t) := by
          change IntegrableOn (fun q => L (U.drift (q, ω))) (Icc 0 t)
          exact L.integrable_comp hi
        exact initial_increment hti hDi hcont (fun q hq => hv₁ q hq x)
      · exact hv₁ s ⟨hs, hst.le⟩ x
    have heq (q : ℝ) (hq : clippedRatio (2 * ‖a‖ + 1) (U.jets (q, ω)) =
        ratioOfJets (U.jets (q, ω))) : (U.state (q, ω)).2 x = B q x - (‖a‖ + 1) := by
      change clippedRatio (2 * ‖a‖ + 1) (U.jets (q, ω)) x - (‖a‖ + 1) = _
      rw [hq]
      change Real.exp (jetValue (jetsOn l (U.HShift (q, ω))) x -
        jetValue (jetsOn l (U.H (q, ω))) x) - (‖a‖ + 1) = _
      rw [jetValue_jetsOn (U.HShift_smooth _), jetValue_jetsOn (U.H_smooth _)]
      rfl
    change (U.state (t, ω)).2 x - (U.state (s, ω)).2 x =
      L (∫ q in s..t, U.drift (q, ω)) + 0
    rw [add_zero, ← hL, heq _ hct, heq _ hcs]
    change _ = ∫ q in s..t, D₁ q x
    rw [← hadd]
    ring

end TangentPaths

end KPZ.HelfferSjostrand.Equation
