module

public import KPZ.Proofs.Sec11.Derivative.ConvolutionLimit
public import KPZ.Proofs.Sec11.Derivative.SliceConvergence
public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Sec11.Derivative.Box
import KPZ.Proofs.Sec11.Derivative.Scales
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sanity

/-! # The negligible convolution errors for the two axial slices -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

/-- Select which endpoint of the kernel varies along a convolution. -/
@[expose] public def axisEndpoints (left : Bool) (x z : Plane) : Plane × Plane :=
  if left then (z, x) else (x, z)

private theorem axis_continuous (left : Bool) (x : Plane) :
    Continuous (axisEndpoints left x) := by
  cases left <;> unfold axisEndpoints <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

private theorem scale_axis (left : Bool) (r : ℝ) (x z : Plane) :
    axisEndpoints left (r • x) (r • z) =
      (r • (axisEndpoints left x z).1, r • (axisEndpoints left x z).2) := by
  cases left <;> rfl

/-- The guarded free height on an axis translated by `a` microscopic time units. -/
@[expose] public noncomputable def guardedFreeAxis {Cw : ℝ} (S : KernelScale Cw)
    (η : Mollifier) (st : OrderedTimes) (a : ℝ) (left : Bool) (x : Plane)
    (ω : S.Ω) (z : Plane) : ℝ :=
  if 2 ≤ S.T * (st.1.2 - st.1.1) then
    let p := axisEndpoints left (S.radius η • x) z
    freeHeight η S.d S.v S.ξ (S.T * st.1.1 + a) (S.T * st.1.2 + a) p.1 p.2 ω
  else 0

/-- The convolution at either end of the rescaled free height has negligible
scaled logarithmic error in probability. -/
public theorem axis_convolution_tendsto
    {η : Mollifier} {Cw : ℝ} (hCw : 1 ≤ Cw) (hbox : PeriodicBoxBounds.Stmt)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {S : ℕ → StationaryScale η Cw}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (hS : StrongLimitAlong P Z S)
    (st : OrderedTimes) (a : ℝ) (left : Bool) (x y : Plane) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => (S n).P {ω | e < |Real.log (∫⁻ z,
      ENNReal.ofReal (heatKernel 1 ((S n).radius η • y - z)) *
        ENNReal.ofReal (Real.exp (guardedFreeAxis (S n).toKernelScale η st a left x ω z))).toReal -
      guardedFreeAxis (S n).toKernelScale η st a left x ω ((S n).radius η • y)| /
        (S n).size η (S n).T}) atTop (𝓝 0) := by
  let S' := fun n => (S n).toKernelScale
  let τ := st.1.2 - st.1.1
  have hτ : 0 < τ := sub_pos.mpr st.2
  have hguard := (time_mul_tendsto hS.1 hτ).eventually_ge_atTop (2 : ℝ)
  let F (n : ℕ) := guardedFreeAxis (S' n) η st a left x
  let eT : C(Plane, Plane × Plane) := ⟨axisEndpoints left x, axis_continuous left x⟩
  let read (f : KernelSlice) : Height := f.comp eT
  have hread : Continuous read := ContinuousMap.continuous_precomp _
  let X (n : ℕ) (ω : (S n).Ω) := read (guardedTranslatedSlice (S' n) η st a ω)
  have hX : TendstoInDistribution X atTop (fun ω => read (kernelSlice (Z ω).1 st))
      (fun n => (S n).P) P := (tendsto_guardedTranslatedSlice hS st a).continuous_comp hread
  have hrel : ∀ᶠ n in atTop, ∀ ω z,
      F n ω ((S' n).radius η • z) - F n ω ((S' n).radius η • y) =
        (S' n).size η (S' n).T * (X n ω z - X n ω y) := by
    filter_upwards [hguard] with n hn ω z
    have hA : 0 < (S' n).size η (S' n).T := zero_lt_one.trans_le
      (one_le_twoEndedGrowthSize η (S n).v (S n).Pp (S n).d (S n).ξp (S n).T)
    have hn' : 2 ≤ (S' n).T * (st.1.2 - st.1.1) := hn
    simp only [F, guardedFreeAxis, ite_eq_left hn', X,
      guardedTranslatedSlice_of_guard _ _ _ _ hn', read, translatedSlice, eT,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, scale_axis]
    rw [← sub_div, mul_div_cancel₀ _ hA.ne']
    ring
  have hF (n : ℕ) (ω : (S' n).Ω) : Measurable (F n ω) := by
    by_cases hn : 2 ≤ (S' n).T * (st.1.2 - st.1.1)
    · have hForm : F n ω = fun z =>
          freeHeight η (S' n).d (S' n).v (S' n).ξ ((S' n).T * st.1.1 + a)
            ((S' n).T * st.1.2 + a) (axisEndpoints left ((S' n).radius η • x) z).1
            (axisEndpoints left ((S' n).radius η • x) z).2 ω :=
        funext fun _ => ite_eq_left hn
      rw [hForm]
      let p (z : Plane) := axisEndpoints left ((S' n).radius η • x) z
      have hp : Continuous p := axis_continuous left _
      have hdl : ENNReal.ofReal (S n).d ≤ (S n).side :=
        (ENNReal.ofReal_le_ofReal (S n).window.d_le_one).trans
          (by simpa only [ENNReal.ofReal_one] using (show (1 : ℝ≥0∞) ≤ (S n).side from
            (by norm_num : (1 : ℝ≥0∞) ≤ 8).trans (S n).side_ge))
      let s := (S n).T * st.1.1 + a
      let t := (S n).T * st.1.2 + a
      have hst : s + 2 ≤ t := by rw [mul_sub] at hn; dsimp [s, t]; linarith
      have hH := (Foundations.twoEndedConvex η (S n).d (S n).v (S n).side
        (S n).window.d_pos (S n).window.v_pos.le hdl (S n).Ω (S n).P (S n).ξ
        (S n).white.toIsWhiteNoise s t hst).2.2.2 ω
      have hheat : Measurable (fun z : Plane => Real.log (heatKernel (t - s) ((p z).2 - (p z).1))) := by
        unfold heatKernel
        fun_prop
      exact ((hH.comp hp).measurable.add hheat)
    · have hForm : F n ω = fun _ => 0 := funext fun _ => ite_eq_right hn
      rw [hForm]
      exact measurable_const
  have hg (p : ℝ≥0∞) (hp : 0 < p) :
      ∃ B : ℝ, ∀ᶠ n in atTop, (S' n).P
        {ω | ¬ ∀ z, F n ω ((S' n).radius η • z) - F n ω ((S' n).radius η • y) ≤
          (S' n).size η (S' n).T * B} < p := by
    obtain ⟨q, hq, hqp⟩ := exists_between hp
    have hqtop : q ≠ ⊤ := ne_top_of_lt hqp
    have hqpos := ENNReal.toReal_pos hq.ne' hqtop
    let s (n : ℕ) := (S' n).T * st.1.1 + a
    obtain ⟨D, hD, hbox'⟩ := eventually_rescaled_box hCw hbox hG hS.1 hτ s hqpos
    let B := D * (2 + 3 * ‖x‖ + ‖y‖) + τ * D ^ 2 / 2 + ‖y - x‖ ^ 2 / (2 * τ)
    refine ⟨B, ?_⟩
    filter_upwards [hbox', hguard, hS.1.1.eventually_gt_atTop 0] with n hn hnG hnT
    let R := (S' n).radius η
    let A := (S' n).size η (S' n).T
    let t := (S' n).T * τ
    let γ := velocity η (S n).d (S n).v (S n).Pp (S n).ξp
    have hEnd : (S n).T * st.1.2 + a = s n + t := by dsimp [s, t, S', τ]; ring
    have hA : 0 < A := zero_lt_one.trans_le
      (one_le_twoEndedGrowthSize η (S n).v (S n).Pp (S n).d (S n).ξp (S n).T)
    refine (measure_mono ?_).trans_lt (hn.trans_le (by rw [ENNReal.ofReal_toReal hqtop]; exact hqp.le))
    intro ω hω
    by_contra hb
    let g (z : Plane) := (twoEndedHeight η (S n).d (S n).v (S n).ξ (s n) (s n + t)
      (R • (axisEndpoints left x z).1) (R • (axisEndpoints left x z).2) ω - γ * t) / A
    have hB (z : Plane) : |g z| ≤ D * (1 + ‖x‖ + ‖z‖) := by
      have hz := not_not.mp hb (axisEndpoints left x z).1 (axisEndpoints left x z).2
      dsimp only [g]
      rw [abs_div, abs_of_nonneg hA.le]
      apply (div_le_iff₀ hA).2
      refine hz.trans_eq ?_
      cases left <;> dsimp [axisEndpoints] <;> ring
    have hf (z : Plane) : F n ω (R • z) =
        A * (g z - ‖z - x‖ ^ 2 / (2 * τ)) + γ * t - Real.log (2 * Real.pi * t) := by
      have hn' : 2 ≤ (S' n).T * (st.1.2 - st.1.1) := hnG
      simp only [F, guardedFreeAxis, ite_eq_left hn', R, scale_axis]
      rw [hEnd, prelimit_free_parabolic (S' n) hτ hnT]
      have hnorm : ‖(axisEndpoints left x z).2 - (axisEndpoints left x z).1‖ = ‖z - x‖ := by
        cases left
        · rfl
        · exact norm_sub_rev _ _
      rw [hnorm]
      change twoEndedHeight η (S n).d (S n).v (S n).ξ (s n) (s n + t)
          (R • (axisEndpoints left x z).1) (R • (axisEndpoints left x z).2) ω -
            A * (‖z - x‖ ^ 2 / (2 * τ)) - Real.log (2 * Real.pi * t) = _
      dsimp only [g]
      simp only [mul_sub, mul_div_cancel₀ _ hA.ne']
      ring
    apply hω
    intro z
    change F n ω (R • z) - F n ω (R • y) ≤ A * B
    rw [hf z, hf y]
    have hh : A * _ ≤ A * B :=
      mul_le_mul_of_nonneg_left (parabolic_axis_bound hD.le hτ x y hB z) hA.le
    linarith only [hh]
  exact convolution_error_tendsto hS.1 hG hF hX y hrel hg he

end KPZ.DerivativeProof
