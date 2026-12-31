module

import KPZ.Proofs.Sec11.Kernels.Scale
public import KPZ.Proofs.Sec11.Derivative.AxisConvolution
import KPZ.Proofs.Sec11.Derivative.EndpointRemoval
import KPZ.Proofs.Sec11.Derivative.KernelConvolution
import KPZ.Proofs.Sec11.Derivative.Scales
import KPZ.Proofs.Sanity

/-! # The shifted and unshifted free heights agree asymptotically at fixed endpoints -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

/-- The guarded difference between free heights whose two physical times differ by one
tends to zero in probability, after division by the fluctuation size. -/
public theorem free_shift_pointwise_tendsto
    {η : Mollifier} {Cw : ℝ} (hCw : 1 ≤ Cw) (hbox : PeriodicBoxBounds.Stmt)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {S : ℕ → StationaryScale η Cw}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (hS : StrongLimitAlong P Z S)
    (st : OrderedTimes) (x y : Plane) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => (S n).P {ω | e <
      |guardedFreeAxis (S n).toKernelScale η st 1 true y ω ((S n).radius η • x) -
        guardedFreeAxis (S n).toKernelScale η st 0 false x ω ((S n).radius η • y)| /
          (S n).size η (S n).T}) atTop (𝓝 0) := by
  let S' := fun n => (S n).toKernelScale
  let A (n : ℕ) := (S n).size η (S n).T
  let τ := st.1.2 - st.1.1
  let R (n : ℕ) := (S n).radius η
  let a (n : ℕ) := (S n).T * st.1.1
  let b (n : ℕ) := (S n).T * st.1.2
  let F₁ (n : ℕ) := guardedFreeAxis (S' n) η st 0 false x
  let F₂ (n : ℕ) := guardedFreeAxis (S' n) η st 1 true y
  let K₁ (n : ℕ) (ω : (S n).Ω) := Real.log (∫⁻ z,
    ENNReal.ofReal (heatKernel 1 (R n • y - z)) * ENNReal.ofReal (Real.exp (F₁ n ω z))).toReal
  let K₂ (n : ℕ) (ω : (S n).Ω) := Real.log (∫⁻ z,
    ENNReal.ofReal (heatKernel 1 (R n • x - z)) * ENNReal.ofReal (Real.exp (F₂ n ω z))).toReal
  let K := fun n => (S n).P {ω | e / 3 < |K₁ n ω - K₂ n ω| / A n}
  have hτ : 0 < τ := sub_pos.mpr st.2
  have hguard := (time_mul_tendsto hS.1 hτ).eventually_ge_atTop (4 : ℝ)
  have he' : 0 < e / 3 := by positivity
  have ha := axis_convolution_tendsto hCw hbox hG hS st 0 false x y he'
  have hb := axis_convolution_tendsto hCw hbox hG hS st 1 true y x he'
  obtain ⟨C, hC, hcut⟩ := endpoint_cut_log_tail η Cw hCw
  have hsize := size_tendsto hS.1 hG
  have hc : Tendsto K atTop (𝓝 0) := by
    let B (n : ℕ) := 2 * (ENNReal.ofReal C / ENNReal.ofReal (Real.exp ((e / 3 * A n) / 2)))
    have hexp : Tendsto (fun n => Real.exp (- (e / 3 * A n / 2))) atTop (𝓝 0) := by
      have h := (hsize.const_mul_atTop he').atTop_div_const (show 0 < (2 : ℝ) by norm_num)
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h
    have hB : Tendsto B atTop (𝓝 0) := by
      have hfin : (2 * ENNReal.ofReal C : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
      have hh := ENNReal.Tendsto.const_mul (a := 2 * ENNReal.ofReal C)
        (ENNReal.tendsto_ofReal hexp) (Or.inr hfin)
      simp only [ENNReal.ofReal_zero, mul_zero] at hh
      convert hh using 1
      funext n
      simp only [B, div_eq_mul_inv, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
        mul_assoc]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [hguard] with n hn
    have hg : 2 ≤ (S' n).T * (st.1.2 - st.1.1) := (by norm_num : (2 : ℝ) ≤ 4).trans hn
    have hst : a n + 4 ≤ b n := by dsimp [a, b, τ] at *; rw [mul_sub] at hn; linarith
    have hA : 0 < A n := zero_lt_one.trans_le
      (one_le_twoEndedGrowthSize η (S n).v (S n).Pp (S n).d (S n).ξp (S n).T)
    have hcon := ae_free_convolutions (η := η) (S n).window.d_pos (S n).window.v_pos.le
      (KernelEstimates.cutoff_le_side (S' n)) (S n).white.toIsWhiteNoise (show a n + 2 ≤ b n by
        linarith)
      (R n • x) (R n • y)
    refine (measure_mono_ae ?_).trans (hcut (S' n) (a n) (b n) hst (R n • x) (R n • y) (e / 3 * A n))
    filter_upwards [hcon] with ω ⟨h₁, h₂⟩ hω
    have hK₁ : K₁ n ω = Real.log (transitionKernel η (S n).d (S n).v (S n).ξ
        (Icc (a n + 1) (b n - 1)) (a n) (b n + 1) (R n • x) (R n • y) ω).toReal := by
      simpa only [K₁, F₁, guardedFreeAxis, ite_eq_left hg, axisEndpoints, Bool.false_eq_true,
        ite_false, add_zero, a, b] using congrArg (fun m : ℝ≥0∞ => Real.log m.toReal) h₁
    have hK₂ : K₂ n ω = Real.log (transitionKernel η (S n).d (S n).v (S n).ξ
        (Icc (a n + 2) (b n)) (a n) (b n + 1) (R n • x) (R n • y) ω).toReal := by
      simpa only [K₂, F₂, guardedFreeAxis, ite_eq_left hg, axisEndpoints, ite_true, a, b] using
        congrArg (fun m : ℝ≥0∞ => Real.log m.toReal) h₂
    change e / 3 < |K₁ n ω - K₂ n ω| / A n at hω
    rw [hK₁, hK₂] at hω
    exact (lt_div_iff₀ hA).1 hω
  have hsum := (ha.add hb).add hc
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => bot_le) (.of_forall fun n => ?_)
  let E₁ := {ω | e / 3 < |K₁ n ω - F₁ n ω (R n • y)| / A n}
  let E₂ := {ω | e / 3 < |K₂ n ω - F₂ n ω (R n • x)| / A n}
  let E₃ := {ω | e / 3 < |K₁ n ω - K₂ n ω| / A n}
  refine (measure_mono (t := (E₁ ∪ E₂) ∪ E₃) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  intro ω hω
  by_contra hn
  have h₁ : |K₁ n ω - F₁ n ω (R n • y)| / A n ≤ e / 3 :=
    le_of_not_gt fun h => hn (Or.inl (Or.inl h))
  have h₂ : |K₂ n ω - F₂ n ω (R n • x)| / A n ≤ e / 3 :=
    le_of_not_gt fun h => hn (Or.inl (Or.inr h))
  have h₃ : |K₁ n ω - K₂ n ω| / A n ≤ e / 3 :=
    le_of_not_gt fun h => hn (Or.inr h)
  have hA : 0 < A n := zero_lt_one.trans_le
    (one_le_twoEndedGrowthSize η (S n).v (S n).Pp (S n).d (S n).ξp (S n).T)
  have hu₁ := (div_le_iff₀ hA).1 h₁
  have hu₂ := (div_le_iff₀ hA).1 h₂
  have hu₃ := (div_le_iff₀ hA).1 h₃
  have hu : |F₂ n ω (R n • x) - F₁ n ω (R n • y)| ≤ e * A n := by
    calc
      _ ≤ |F₂ n ω (R n • x) - K₁ n ω| + |K₁ n ω - F₁ n ω (R n • y)| := abs_sub_le _ _ _
      _ ≤ (|F₂ n ω (R n • x) - K₂ n ω| + |K₂ n ω - K₁ n ω|) +
          |K₁ n ω - F₁ n ω (R n • y)| := add_le_add (abs_sub_le _ _ _) le_rfl
      _ ≤ e * A n := by
        rw [abs_sub_comm (F₂ n ω (R n • x)) (K₂ n ω), abs_sub_comm (K₂ n ω) (K₁ n ω)]
        linarith only [hu₁, hu₂, hu₃]
  exact (not_lt_of_ge ((div_le_iff₀ hA).2 hu)) hω

end KPZ.DerivativeProof
