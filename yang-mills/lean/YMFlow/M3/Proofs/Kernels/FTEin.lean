module

public import YMFlow.M3.Proofs.Kernels.FTSchw2

/-!
# l.kernels, helper: the function `Ein`

`Ein(b) = ∫_0^b (1 - e^{-v})/v dv`: derivative, `|Ein b| ≤ b`, and `Ein b = log b + c₀ + J b` with
`0 ≤ J b ≤ e^{-b}/b` (`J b = ∫_b^∞ e^{-v}/v dv`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace YMFlow.M3.Proofs.Kernels

/-- `(1 - e^{-v})/v`. -/
def einI (v : ℝ) : ℝ := (1 - Real.exp (-v)) / v

/-- `Ein(b) = ∫_0^b (1 - e^{-v})/v dv`. -/
def Ein (b : ℝ) : ℝ := ∫ v in (0 : ℝ)..b, einI v

lemma einI_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ einI v :=
  div_nonneg (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hv)]) hv

lemma einI_le_one {v : ℝ} (hv : 0 ≤ v) : einI v ≤ 1 := by
  rcases hv.eq_or_lt with h | h
  · simp [einI, ← h]
  · rw [einI, div_le_one h]
    linarith [Real.add_one_le_exp (-v)]

lemma measurable_einI : Measurable einI := by
  unfold einI; fun_prop

lemma continuousAt_einI {v : ℝ} (hv : v ≠ 0) : ContinuousAt einI v := by
  unfold einI
  exact ContinuousAt.div (by fun_prop) continuousAt_id hv

lemma intervalIntegrable_einI {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable einI volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    measurable_einI.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun v hv => ?_)
  have hv0 : 0 ≤ v := by
    rcases hv with ⟨h1, _⟩
    exact (le_min ha hb).trans (le_of_lt h1)
  rw [Real.norm_eq_abs, abs_of_nonneg (einI_nonneg hv0)]
  exact einI_le_one hv0

lemma hasDerivAt_Ein {b : ℝ} (hb : 0 < b) : HasDerivAt Ein (einI b) b :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_einI le_rfl hb.le)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun v hv => continuousAt_einI
      (ne_of_gt (show (0 : ℝ) < v from hv))) b hb) (continuousAt_einI hb.ne')

lemma abs_Ein_le {b : ℝ} (hb : 0 ≤ b) : |Ein b| ≤ b := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b) (C := 1)
    (f := einI) fun v hv => by
      have hv0 : 0 ≤ v := by
        rcases hv with ⟨h1, _⟩
        exact (le_min le_rfl hb).trans (le_of_lt h1)
      rw [Real.norm_eq_abs, abs_of_nonneg (einI_nonneg hv0)]
      exact einI_le_one hv0
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hb, one_mul] at h
  exact h

lemma tendsto_Ein_zero : Tendsto Ein (𝓝[≥] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε, hε, fun b hb hd => ?_⟩
  rw [Real.dist_eq, sub_zero] at hd ⊢
  have hb0 : 0 ≤ b := hb
  rw [abs_of_nonneg hb0] at hd
  exact (abs_Ein_le hb0).trans_lt hd

/-- The `s`-integral of the Schwinger representation of `e^{-|k|²}|k|^{-4}(e^{ik·x} - 1)`. -/
lemma schw2_s_integral {c : ℝ} (hc : 0 < c) :
    ∫ s in Ioi (1 : ℝ), (s - 1) * ((π / s) ^ 2 * (Real.exp (-(c / (4 * s))) - 1)) =
      π ^ 2 * (-Ein (c / 4) + 1 - (1 - Real.exp (-(c / 4))) / (c / 4)) := by
  have e : ∀ s : ℝ, -(c / (4 * s)) = -(c / 4) * s⁻¹ := fun s => by ring
  simp_rw [e]
  have hβ : 0 < c / 4 := by positivity
  set F : ℝ → ℝ := fun s => π ^ 2 * (Ein (c / 4 * s⁻¹) - s⁻¹ + (1 - Real.exp (-(c / 4) * s⁻¹)) / (c / 4))
  have hd : ∀ s ∈ Ici (1 : ℝ),
      HasDerivAt F ((s - 1) * ((π / s) ^ 2 * (Real.exp (-(c / 4) * s⁻¹) - 1))) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
    have hi := hasDerivAt_inv hs0.ne'
    have h1 := (hasDerivAt_Ein (show 0 < c / 4 * s⁻¹ by positivity)).comp s (hi.const_mul (c / 4))
    have h2 := ((h1.sub hi).add (((hi.const_mul (-(c / 4))).exp.const_sub 1).div_const (c / 4))).const_mul
      (π ^ 2)
    refine h2.congr_deriv ?_
    simp only [einI]
    field_simp
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun s : ℝ => c / 4 * s⁻¹) atTop (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h0.const_mul (c / 4), ?_⟩
      filter_upwards [eventually_gt_atTop 0] with s hs
      exact (by positivity : (0 : ℝ) ≤ c / 4 * s⁻¹)
    have h2 := (Real.continuous_exp.tendsto _).comp (h0.const_mul (-(c / 4)))
    simp only [mul_zero, Real.exp_zero] at h2
    have h3 := (((tendsto_Ein_zero.comp h1).sub h0).add ((h2.const_sub 1).div_const (c / 4))).const_mul
      (π ^ 2)
    simp only [sub_self, zero_div, add_zero, mul_zero] at h3
    exact h3
  have hn : ∀ s ∈ Ioi (1 : ℝ), (s - 1) * ((π / s) ^ 2 * (Real.exp (-(c / 4) * s⁻¹) - 1)) ≤ 0 := by
    intro s hs
    have hs1 : (1 : ℝ) < s := hs
    have hs0 : 0 < s := lt_trans one_pos hs1
    refine mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
    have : -(c / 4) * s⁻¹ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith [Real.exp_le_one_iff.2 this]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_Ioi_deriv_of_nonpos' hd hn ht) ht]
  simp only [F, inv_one, mul_one]
  ring

/-- The tail `J b = ∫_b^∞ e^{-v}/v dv`. -/
def Jt (b : ℝ) : ℝ := ∫ v in Ioi b, Real.exp (-v) / v

lemma integrableOn_Jt {b : ℝ} (hb : 0 < b) : IntegrableOn (fun v => Real.exp (-v) / v) (Ioi b) := by
  refine ((integrableOn_exp_neg_Ioi b).mul_const b⁻¹).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun v hv => ?_) measurableSet_Ioi
    have hv0 : 0 < v := lt_trans hb hv
    exact (ContinuousAt.div (by fun_prop) continuousAt_id hv0.ne').continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv => ?_)
    have hv0 : 0 < v := lt_trans hb hv
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hv0.le), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hb (le_of_lt hv)) (Real.exp_pos _).le

lemma Jt_nonneg (b : ℝ) (hb : 0 < b) : 0 ≤ Jt b :=
  setIntegral_nonneg measurableSet_Ioi fun _ hv =>
    div_nonneg (Real.exp_pos _).le (lt_trans hb hv).le

lemma Jt_le {b : ℝ} (hb : 0 < b) : Jt b ≤ Real.exp (-b) / b := by
  have h := setIntegral_mono_on (integrableOn_Jt hb) ((integrableOn_exp_neg_Ioi b).mul_const b⁻¹)
    measurableSet_Ioi fun v hv => by
      have hv0 : 0 < v := lt_trans hb hv
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hb (le_of_lt hv)) (Real.exp_pos _).le
  rw [integral_mul_const, integral_exp_neg_Ioi, ← div_eq_mul_inv] at h
  exact h

lemma hasDerivAt_Ein_sub_log {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun b => Ein b - Real.log b) (-(Real.exp (-b) / b)) b := by
  refine ((hasDerivAt_Ein hb).sub (Real.hasDerivAt_log hb.ne')).congr_deriv ?_
  simp only [einI]
  field_simp
  ring

/-- **`Ein b = log b + c₀ + J b`**, `c₀ = Ein 1 - J 1`. -/
lemma Ein_eq {b : ℝ} (hb : 0 < b) : Ein b = Real.log b + (Ein 1 - Jt 1) + Jt b := by
  have h1 : Ein b - Real.log b - (Ein 1 - Real.log 1) = ∫ v in (1 : ℝ)..b, -(Real.exp (-v) / v) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun b => Ein b - Real.log b)
      (fun v hv => ?_) ?_).symm
    · have : 0 < v := lt_of_lt_of_le (lt_min one_pos hb) hv.1
      exact hasDerivAt_Ein_sub_log this
    · refine ContinuousOn.intervalIntegrable fun v hv => ?_
      have : 0 < v := lt_of_lt_of_le (lt_min one_pos hb) hv.1
      exact (ContinuousAt.neg (ContinuousAt.div (by fun_prop) continuousAt_id this.ne')).continuousWithinAt
  have h2 := intervalIntegral.integral_Ioi_sub_Ioi' (integrableOn_Jt one_pos) (integrableOn_Jt hb)
  rw [intervalIntegral.integral_neg, ← h2, Real.log_one] at h1
  simp only [Jt]
  linarith

end YMFlow.M3.Proofs.Kernels
