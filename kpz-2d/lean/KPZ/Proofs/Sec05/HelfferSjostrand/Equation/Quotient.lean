module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.CompactPath
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Average
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Spatial
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# The initial difference quotient in (2.4)

The quotient of the tangent increment converges in mean square in the supremum
norm. The estimate follows from continuity of the drift at zero and the
mean-square bound for a time average.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Laplacian Topology

namespace KPZ.HelfferSjostrand.Equation

open Foundations Foundations.FlowExistence

attribute [local instance] secondCountable_spatialJets

/-- Restriction to a compact set of spatial representatives. -/
private noncomputable def restrictHeight {l : ℝ≥0∞} (g : PeriodicHeight l) :
    C(Representatives l, ℝ) :=
  g.1.toContinuousMap.restrict _

private theorem norm_restrictHeight {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (g : PeriodicHeight l) : ‖restrictHeight g‖ = ‖g‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    exact (Real.norm_eq_abs _).trans_le (PeriodicHeight.abs_apply_le_norm g x)
  · apply (PeriodicHeight.norm_le_iff (norm_nonneg _)).mpr
    intro x
    let y : Representatives l := ⟨torusRep l x, by
      simpa only [Metric.mem_closedBall, dist_zero_right] using Tools.norm_torusRep_le hl hlt x⟩
    have H := Tools.apply_torusRep g.isPeriodic x
    change g.1 (torusRep l x) = g.1 x at H
    rw [← H, ← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm (restrictHeight g) y

namespace TangentPaths

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {h : Height} {a : PeriodicHeight l}

variable (U : TangentPaths P η d v ξ h a)

private noncomputable def initialDrift (h : Height) (a : PeriodicHeight l) (x : Plane) : ℝ :=
  Δ (a.1 : Plane → ℝ) x / 2 + fderiv ℝ h x (gradient (a.1 : Plane → ℝ) x)

omit [IsProbabilityMeasure P] in
private theorem initialDrift_eq (ha : ContDiff ℝ (⊤ : ℕ∞) (a.1 : Plane → ℝ)) (x : Plane) :
    initialDrift h a x = Real.exp (U.hShift x - h x) *
      (kpzDrift (pairPotential η d v 0) U.hShift x - kpzDrift (pairPotential η d v 0) h x) := by
  have he (y : Plane) : Real.exp (U.hShift y - h y) = a.1 y + (‖a‖ + 1) := by
    rw [U.shift_eq y, add_sub_cancel_left, Real.exp_log (U.positive y)]
  exact (tangent_initial_drift (U.smooth.of_le (by simp)) (U.smoothShift.of_le (by simp))
    (ha.of_le (by simp)) _ _ he x).symm

include U in
omit [IsProbabilityMeasure P] in
private theorem initialDrift_continuous (ha : ContDiff ℝ (⊤ : ℕ∞) (a.1 : Plane → ℝ)) :
    Continuous (initialDrift h a) := by
  rw [funext (U.initialDrift_eq ha)]
  exact (Real.continuous_exp.comp (U.hShift.continuous.sub h.continuous)).mul
    ((kpzDrift_smooth _ U.smoothShift).continuous.sub (kpzDrift_smooth _ U.smooth).continuous)

include U in
omit [IsProbabilityMeasure P] in
private theorem initialDrift_periodic (ha : ContDiff ℝ (⊤ : ℕ∞) (a.1 : Plane → ℝ)) :
    IsPeriodic l (initialDrift h a) := by
  intro b hb x
  simp only [U.initialDrift_eq ha, U.periodic b hb x, U.periodicShift b hb x,
    kpzDrift_periodic _ U.periodic b hb x, kpzDrift_periodic _ U.periodicShift b hb x]

omit [IsProbabilityMeasure P] in
private theorem initialDrift_restrict (hl : 0 < l) (hlt : l < ⊤)
    (ha : ContDiff ℝ (⊤ : ℕ∞) (a.1 : Plane → ℝ)) :
    (driftOn (pairPotential η d v 0) (2 * ‖a‖ + 1)
      (jetsOn l h, jetsOn l U.hShift)).2 = restrictHeight (toPeriodic l (initialDrift h a)) := by
  ext x
  have he : Real.exp (U.hShift x - h x) = a.1 x + (‖a‖ + 1) := by
    rw [U.shift_eq x, add_sub_cancel_left, Real.exp_log (U.positive x)]
  have he' : Real.exp (U.hShift x - h x) ≤ 2 * ‖a‖ + 1 := by
    rw [he]
    have hn := (abs_le.mp (PeriodicHeight.abs_apply_le_norm a x)).2
    linarith only [hn]
  change clippedRatio (2 * ‖a‖ + 1) (jetsOn l h, jetsOn l U.hShift) x *
    (driftOfJets (pairPotential η d v 0) (jetsOn l U.hShift) x -
      driftOfJets (pairPotential η d v 0) (jetsOn l h) x) =
    (toPeriodic l (initialDrift h a)).1 x
  rw [clippedRatio_jetsOn U.smooth U.smoothShift x he',
    driftOfJets_jetsOn U.smooth, driftOfJets_jetsOn U.smoothShift,
    PeriodicHeight.toPeriodic_apply hl hlt (U.initialDrift_continuous ha)
      (U.initialDrift_periodic ha), U.initialDrift_eq ha]

include U in
/-- The tangent quotient converges in mean square at time zero to the spatial
operator in (2.4) applied to the test direction. -/
public theorem tangent_quotient_square (hStart : SmoothStart.Stmt) (hTang : FlowTangent.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (ha : ContDiff ℝ (⊤ : ℕ∞) (a.1 : Plane → ℝ)) :
    Tendsto (fun t : ℝ => ∫⁻ ω,
      ‖t⁻¹ • (flowTangent η d v ξ 0 t h ω a - a) -
        toPeriodic l (fun x => Δ (a.1 : Plane → ℝ) x / 2 +
          fderiv ℝ h x (gradient (a.1 : Plane → ℝ) x))‖ₑ ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let G (J : PairJets l) := (driftOn (pairPotential η d v 0) (2 * ‖a‖ + 1) J).2
  let b := restrictHeight (toPeriodic l (initialDrift h a))
  have hGc : Continuous G := continuous_snd.comp (continuous_driftOn _ _)
  have he : G (jetsOn l h, jetsOn l U.hShift) = b := U.initialDrift_restrict hl hlt ha
  have hb (J : PairJets l) : ‖G J‖ ≤
      ((1 + (2 * ‖a‖ + 1)) * (2 + |pairPotential η d v 0|)) * (1 + ‖J‖) ^ 2 :=
    (norm_snd_le _).trans (norm_driftOn_le _ (by positivity) J)
  have ht := U.observation_square_initial (G := G) hStart hd hv hdl hlt hξ
    hGc (by positivity) 2 hb
  rw [he] at ht
  let D (p : ℝ × Ω) := G (U.jets p) - b
  have hDm : Measurable D := (hGc.measurable.comp U.jets_measurable).sub_const _
  refine (timeAverage_tendsto_zero (D := D) hDm ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t htpos
  have htpos : 0 < t := htpos
  apply lintegral_congr_ae
  filter_upwards [U.ae_compact_increment hStart hTang hd hv hdl hlt hξ (s := 0) le_rfl
    htpos, U.ae_state_values hTang hd hv hdl hlt hξ t htpos.le] with ω hi hA
  let L : CompactPair l →L[ℝ] C(Representatives l, ℝ) := ContinuousLinearMap.snd ℝ _ _
  have hI := L.intervalIntegral_comp_comm hi.1
  have heq : (∫ q in 0..t, G (U.jets (q, ω))) = (U.state (t, ω)).2 - (U.state (0, ω)).2 := by
    change (∫ q in 0..t, L (U.drift (q, ω))) = _
    rw [hI]
    have H := congrArg Prod.snd hi.2
    change (U.state (t, ω)).2 - (U.state (0, ω)).2 =
      L (∫ q in 0..t, U.drift (q, ω)) + 0 at H
    simpa only [add_zero] using H.symm
  have hsub : IntervalIntegrable (fun q => G (U.jets (q, ω))) volume 0 t :=
    ⟨L.integrable_comp hi.1.1, L.integrable_comp hi.1.2⟩
  have hD : t⁻¹ • (∫ q in 0..t, D (q, ω)) =
      t⁻¹ • ((U.state (t, ω)).2 - (U.state (0, ω)).2) - b := by
    change t⁻¹ • (∫ q in 0..t, G (U.jets (q, ω)) - b) = _
    rw [intervalIntegral.integral_sub hsub intervalIntegrable_const, heq,
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
      inv_mul_cancel₀ htpos.ne', one_smul]
  have hzero (x : Representatives l) : (U.state (0, ω)).2 x = a.1 x := by
    have hu : U.H (0, ω) = h := by simp only [H, startedHeight, lt_irrefl, ite_false]
    have hu' : U.HShift (0, ω) = U.hShift := by
      simp only [HShift, startedHeight, lt_irrefl, ite_false]
    have hh := U.shift_eq x
    have hex : Real.exp (U.hShift x - h x) = a.1 x + (‖a‖ + 1) := by
      rw [hh, add_sub_cancel_left, Real.exp_log (U.positive x)]
    have hb' : a.1 x + (‖a‖ + 1) ≤ 2 * ‖a‖ + 1 := by
      have hn := (abs_le.mp (PeriodicHeight.abs_apply_le_norm a x)).2
      linarith only [hn]
    change clippedRatio (2 * ‖a‖ + 1) (jetsOn l (U.H (0, ω)), jetsOn l (U.HShift (0, ω))) x -
        (‖a‖ + 1) = _
    rw [hu, hu', clippedRatio_jetsOn U.smooth U.smoothShift x (hex ▸ hb'), hex,
      add_sub_cancel_right]
  let Q := t⁻¹ • (flowTangent η d v ξ 0 t h ω a - a) - toPeriodic l (initialDrift h a)
  have hhq : restrictHeight Q = t⁻¹ • ((U.state (t, ω)).2 - (U.state (0, ω)).2) - b := by
    ext x
    change t⁻¹ * ((flowTangent η d v ξ 0 t h ω a).1 x - a.1 x) - b x =
      t⁻¹ * ((U.state (t, ω)).2 x - (U.state (0, ω)).2 x) - b x
    rw [(hA x).2, hzero x]
  change ‖t⁻¹ • (∫ q in 0..t, D (q, ω))‖ₑ ^ 2 = ‖Q‖ₑ ^ 2
  rw [hD, ← hhq, ← ofReal_norm, norm_restrictHeight hl hlt, ofReal_norm]

end TangentPaths

end KPZ.HelfferSjostrand.Equation
