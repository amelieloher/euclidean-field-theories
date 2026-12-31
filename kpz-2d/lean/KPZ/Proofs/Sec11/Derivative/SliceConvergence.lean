module

public import KPZ.Proofs.Sec11.Derivative.ShiftedSlice
import KPZ.Proofs.Sec11.Derivative.Scales
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-! # Distributional convergence of a microscopically translated slice -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace KPZ.DerivativeProof

/-- Use the same duration guard for translated and untranslated slices. -/
@[expose] public noncomputable def guardedTranslatedSlice
    {Cw : ℝ} (S : KernelScale Cw) (η : Mollifier) (st : OrderedTimes) (c : ℝ) (ω : S.Ω) :
    KernelSlice :=
  if h : 2 ≤ S.T * (st.1.2 - st.1.1) then
    translatedSlice S η S.ξ S.white.toIsWhiteNoise st c h ω
  else 0

/-- Beyond the guard the translated slice uses the physical free-height formula. -/
public theorem guardedTranslatedSlice_of_guard {Cw : ℝ} (S : KernelScale Cw) (η : Mollifier)
    (st : OrderedTimes) (c : ℝ) (h : 2 ≤ S.T * (st.1.2 - st.1.1)) :
    guardedTranslatedSlice S η st c = translatedSlice S η S.ξ S.white.toIsWhiteNoise st c h :=
  funext fun _ => dite_eq_left h

private theorem guarded_off {Cw : ℝ} (S : KernelScale Cw) (η : Mollifier)
    (st : OrderedTimes) (c : ℝ) (h : ¬ 2 ≤ S.T * (st.1.2 - st.1.1)) :
    guardedTranslatedSlice S η st c = fun _ => 0 :=
  funext fun _ => dite_eq_right h

/-- A fixed microscopic time shift preserves the marginal distributional limit of
a spatial slice. -/
public theorem tendsto_guardedTranslatedSlice
    {η : Mollifier} {Cw : ℝ} {S : ℕ → StationaryScale η Cw}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (hS : StrongLimitAlong P Z S)
    (st : OrderedTimes) (c : ℝ) :
    TendstoInDistribution (fun n => guardedTranslatedSlice (S n).toKernelScale η st c) atTop
      (fun ω => kernelSlice (Z ω).1 st) (fun n => (S n).P) P := by
  let eval (p : (Fin 1 → KernelSlice) × (Fin 0 → Height)) := p.1 0
  have heval : Continuous eval := (continuous_apply 0).comp continuous_fst
  have ht := (hS.2.2 1 0 (fun _ => st) Fin.elim0).continuous_comp heval
  have hbase : TendstoInDistribution (fun n => (S n).toKernelScale.continuousSlice η st)
      atTop (fun ω => kernelSlice (Z ω).1 st) (fun n => (S n).P) P := ht
  have hY (n : ℕ) : AEMeasurable (guardedTranslatedSlice (S n).toKernelScale η st c) (S n).P := by
    by_cases hn : 2 ≤ (S n).T * (st.1.2 - st.1.1)
    · rw [guardedTranslatedSlice_of_guard _ _ _ _ hn]
      apply Measurable.aemeasurable
      apply ContinuousMap.measurable_iff_eval.2
      intro z
      have hdl : ENNReal.ofReal (S n).d ≤ (S n).side :=
        (ENNReal.ofReal_le_ofReal (S n).window.d_le_one).trans
          (by simpa only [ENNReal.ofReal_one] using (show (1 : ℝ≥0∞) ≤ (S n).side from
            (by norm_num : (1 : ℝ≥0∞) ≤ 8).trans (S n).side_ge))
      have hm := (Foundations.twoEndedConvex η (S n).d (S n).v (S n).side
        (S n).window.d_pos (S n).window.v_pos.le hdl (S n).Ω (S n).P (S n).ξ
        (S n).white.toIsWhiteNoise ((S n).T * st.1.1 + c) ((S n).T * st.1.2 + c)
        (by rw [mul_sub] at hn; linarith)).2.1 ((S n).radius η • z.1) ((S n).radius η • z.2)
      exact ((hm.add_const _).sub_const _).div_const _
    · rw [guarded_off _ _ _ _ hn]
      exact measurable_const.aemeasurable
  refine ⟨hY, hbase.aemeasurable_limit, hbase.tendsto.congr' ?_⟩
  have hτ : 0 < st.1.2 - st.1.1 := sub_pos.mpr st.2
  filter_upwards [(time_mul_tendsto hS.1 hτ).eventually_ge_atTop (2 : ℝ)] with n hn
  apply Subtype.ext
  exact (by
    rw [guardedTranslatedSlice_of_guard _ _ _ _ hn]
    exact (translatedSlice_law (S n).toKernelScale η st c hn).symm)

end KPZ.DerivativeProof
