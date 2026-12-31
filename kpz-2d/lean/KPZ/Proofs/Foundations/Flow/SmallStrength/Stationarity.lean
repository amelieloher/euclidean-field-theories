module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Foundations.Value
import KPZ.Proofs.Foundations.Flow.SmallStrength.Moment
import KPZ.Proofs.Foundations.Flow.SmallStrength.HeatLimit
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Mixing
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Stationary two-point exponential moments
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations.SmallStrengthProof

private theorem smoothed_add_const {s : ℝ} (hs : 0 < s) {h : Height}
    {C : ℝ} (hC : ∀ z, |h z| ≤ C) (b : ℝ) (x : Plane) :
    smoothedHeight s (h + ContinuousMap.const Plane b : Height) x = smoothedHeight s h x + b := by
  have hp := HeightHeat.average_pos hs h.continuous.measurable
    (fun z => (le_abs_self (h z)).trans (hC z)) x
  simp only [smoothedHeight, ContinuousMap.add_apply, ContinuousMap.const_apply, Real.exp_add,
    ← mul_assoc, integral_mul_const, Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp]

private noncomputable def expSmoothed (s a : ℝ) (x y : Plane) (h : Height) : ℝ≥0∞ :=
  let g := h + ContinuousMap.const Plane (-h 0)
  ENNReal.ofReal (Real.exp (a * (smoothedHeight s g x - smoothedHeight s g y)))

private theorem expSmoothed_measurable (s a : ℝ) (x y : Plane) :
    Measurable (expSmoothed s a x y) := by
  have hg : Continuous (fun h : Height => h + ContinuousMap.const Plane (-h 0)) :=
    continuous_id.add (ContinuousMap.continuous_const'.comp (continuous_eval_const 0).neg)
  have he (z : Plane) : Measurable (fun h : Height =>
      smoothedHeight s (h + ContinuousMap.const Plane (-h 0) : Height) z) :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk hg.measurable).prodMk measurable_const)
  exact (measurable_const.mul ((he x).sub (he y))).exp.ennreal_ofReal

private theorem expSmoothed_add (s a : ℝ) (x y : Plane) (h : Height) (b : ℝ) :
    expSmoothed s a x y (h + ContinuousMap.const Plane b) = expSmoothed s a x y h := by
  have he : (h + ContinuousMap.const Plane b) +
      ContinuousMap.const Plane (-(h + ContinuousMap.const Plane b) 0) =
      h + ContinuousMap.const Plane (-h 0) := by
    ext z
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    ring
  exact congrArg (fun g : Height =>
    ENNReal.ofReal (Real.exp (a * (smoothedHeight s g x - smoothedHeight s g y)))) he

private theorem expSmoothed_eq {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (a : ℝ) (x y : Plane) {h : Height} (hh : IsPeriodic l h) :
    expSmoothed s a x y h =
      ENNReal.ofReal (Real.exp (a * (smoothedHeight s h x - smoothedHeight s h y))) := by
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  unfold expSmoothed
  dsimp only
  rw [smoothed_add_const hs hC, smoothed_add_const hs hC, add_sub_add_right_eq_sub]

/-- Stationarity transfers the exponential estimate to two point evaluations. -/
public theorem stationary_exp_difference (hV : ValueDriftCentres.Stmt) (hK : StationaryKernel.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (hpair : ∀ s : ℝ, 0 < s → ∀ h : Height, IsPeriodic l h → ∀ x y : Plane,
      let m := maximiser s h x
      let n := maximiser s h y
      let Q := pairing η d v l
      |Q m m - Q m n - Q n m + Q n n| ≤ B * v * Real.exp (-c * s) ∧
      |Q m m - Q n n| ≤ B * v * Real.exp (-c * s))
    {a : ℝ} (ha0 : 0 ≤ a) (ha : (a ^ 2 + |a|) * B * v ≤ c)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (x y : Plane) :
    (∫⁻ h, ENNReal.ofReal (Real.exp (a * (h x - h y))) ∂μ) ≤
      ENNReal.ofReal (2 * Real.exp 1) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let _ : IsProbabilityMeasure μ := hμ.1
  obtain ⟨C, b, hb, hmix⟩ := smoothedHeightMixing l hl hlt
  have hmass (s : ℝ) (hs : 0 < s) :
      (∫⁻ h, expSmoothed s a x y h ∂μ) ≤ ENNReal.ofReal (2 * Real.exp 1) := by
    have hexp : Tendsto (fun S : ℝ => (a * C) * Real.exp (-b * S)) atTop (𝓝 0) := by
      simpa only [neg_mul, mul_zero, Function.comp_apply, id_eq] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          ((tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id)).const_mul (a * C)
    obtain ⟨S, hS, hS1, hSsmall⟩ : ∃ S : ℝ, s ≤ S ∧ 1 ≤ S ∧
        (a * C) * Real.exp (-b * S) < 1 :=
      ((eventually_ge_atTop s).and ((eventually_ge_atTop (1 : ℝ)).and
        (hexp.eventually (gt_mem_nhds zero_lt_one)))).exists
    let T := S - s
    have hT : 0 ≤ T := sub_nonneg.mpr hS
    have hTS : T < S := sub_lt_self _ hs
    have hST : S - T = s := by dsimp only [T]; ring
    let Φ := expSmoothed s a x y
    rw [← hK η d v l hd hv hdl hlt μ hμ Ω P ξ hξ 0 T hT Φ
      (expSmoothed_measurable s a x y) (expSmoothed_add s a x y)]
    calc
      _ ≤ ∫⁻ _ : Height, ENNReal.ofReal (2 * Real.exp 1) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hμ.2.1] with h hh
        obtain ⟨hI, he⟩ := exp_increment hV hd hv hdl hlt hξ hB hc hpair ha hh.1 x y hT hTS
        let E (ω : Ω) := Real.exp (a *
          (valueAlong η d v ξ S T h x ω - valueAlong η d v ξ S T h y ω))
        have hinit : a * (smoothedHeight S h x - smoothedHeight S h y) ≤ 1 := calc
          _ ≤ a * |smoothedHeight S h x - smoothedHeight S h y| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) ha0
          _ ≤ a * (C * Real.exp (-b * S)) :=
            mul_le_mul_of_nonneg_left (hmix S hS1 h hh.1 x y).1 ha0
          _ ≤ 1 := by rw [← mul_assoc]; exact hSsmall.le
        calc
          _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp 1 * E ω) ∂P := by
            apply lintegral_mono_ae
            filter_upwards [(flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 T hT).2.2.1]
              with ω hω
            dsimp only [Φ]
            rw [expSmoothed_eq hl hlt hs a x y (hω h hh.1).1]
            apply ENNReal.ofReal_le_ofReal
            dsimp only [E, valueAlong]
            rw [hST, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            linarith only [hinit, show
              a * (smoothedHeight s (flow η d v ξ 0 T h ω) x -
                smoothedHeight s (flow η d v ξ 0 T h ω) y) =
              a * ((smoothedHeight s (flow η d v ξ 0 T h ω) x - smoothedHeight S h x) -
                (smoothedHeight s (flow η d v ξ 0 T h ω) y - smoothedHeight S h y)) +
              a * (smoothedHeight S h x - smoothedHeight S h y) by ring]
          _ ≤ _ := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul (Real.exp 1))
              (ae_of_all _ (fun ω => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)),
              integral_const_mul, mul_comm 2]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
      _ = _ := by simp
  let r (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let F (n : ℕ) := expSmoothed (r n ^ 2) a x y
  have hlim : ∀ᵐ h ∂μ,
      liminf (fun n => F n h) atTop = ENNReal.ofReal (Real.exp (a * (h x - h y))) := by
    filter_upwards [hμ.2.1] with h hh
    obtain ⟨D, hD⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh.1
    have hx := smoothed_tendsto hr hr0 hD x
    have hy := smoothed_tendsto hr hr0 hD y
    have hhL := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp ((hx.sub hy).const_mul a))
    refine (hhL.congr (fun n => ?_)).liminf_eq
    exact (expSmoothed_eq hl hlt (sq_pos_of_pos (hr n)) a x y hh.1).symm
  rw [← lintegral_congr_ae hlim]
  exact (lintegral_liminf_le (fun n => expSmoothed_measurable (r n ^ 2) a x y)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall (fun n => hmass _ (sq_pos_of_pos (hr n)))))

end KPZ.Foundations.SmallStrengthProof
