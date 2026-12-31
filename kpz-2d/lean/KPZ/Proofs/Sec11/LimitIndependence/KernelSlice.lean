module

import KPZ.Proofs.Sec11.Kernels.Scale
public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-! Continuity and measurability of the spatial kernel slices used in the fixed-time
limit (Section 11.1 and Step 2 of the proof of Theorem 11.1). -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

variable {η : Mollifier} {Cw : ℝ}

private theorem kernel_continuous (B : KernelScale Cw) (st : OrderedTimes)
    (ht : 2 ≤ B.T * (st.1.2 - st.1.1)) (ω : B.Ω) :
    Continuous (fun z : Plane × Plane => B.landscape η st.1.1 st.1.2 z.1 z.2 ω) := by
  have hdur : 0 < B.T * st.1.2 - B.T * st.1.1 := by rw [← mul_sub]; linarith
  have htimes : B.T * st.1.1 + 2 ≤ B.T * st.1.2 := by rw [mul_sub] at ht; linarith
  have hc := (Foundations.twoEndedConvex η B.d B.v B.side B.window.d_pos B.window.v_pos.le
    (KernelEstimates.cutoff_le_side B) B.Ω B.P B.ξ B.white.toIsWhiteNoise (B.T * st.1.1)
    (B.T * st.1.2) htimes).2.2.2 ω
  unfold KernelScale.landscape freeHeight
  have hm : Continuous fun z : Plane × Plane => (B.radius η • z.1, B.radius η • z.2) :=
    (continuous_fst.const_smul (B.radius η)).prodMk (continuous_snd.const_smul (B.radius η))
  have hdiff : Continuous fun z : Plane × Plane => B.radius η • z.2 - B.radius η • z.1 :=
    (continuous_snd.const_smul (B.radius η)).sub (continuous_fst.const_smul (B.radius η))
  have hh : Continuous fun z : Plane × Plane =>
      heatKernel (B.T * st.1.2 - B.T * st.1.1) (B.radius η • z.2 - B.radius η • z.1) := by
    unfold heatKernel
    exact continuous_const.mul (Real.continuous_exp.comp ((hdiff.norm.pow 2).neg.div_const _))
  exact (((hc.comp hm).add (hh.log fun z =>
    (KPZ.Foundations.HeightHeat.kernel_pos hdur _).ne')).sub continuous_const).div_const _

/-- On its guarded time domain, the bundled kernel slice evaluates to the rescaled free height. -/
public theorem fixedTimes_continuousSlice_apply (B : KernelScale Cw) (st : OrderedTimes)
    (ht : 2 ≤ B.T * (st.1.2 - st.1.1)) (ω : B.Ω) (x y : Plane) :
    B.continuousSlice η st ω (x, y) = B.landscape η st.1.1 st.1.2 x y ω := by
  classical
  simp only [KernelScale.continuousSlice, ite_eq_left ht,
    dite_eq_left (kernel_continuous B st ht ω), ContinuousMap.coe_mk]

/-- Every prelimit kernel slice is a measurable random element of the compact-open space. -/
public theorem fixedTimes_measurable_continuousSlice (B : KernelScale Cw) (st : OrderedTimes) :
    Measurable (B.continuousSlice η st) := by
  by_cases ht : 2 ≤ B.T * (st.1.2 - st.1.1)
  · apply ContinuousMap.measurable_iff_eval.2
    rintro ⟨x, y⟩
    simp_rw [fixedTimes_continuousSlice_apply B st ht]
    have htimes : B.T * st.1.1 + 2 ≤ B.T * st.1.2 := by rw [mul_sub] at ht; linarith
    have hm := (Foundations.twoEndedConvex η B.d B.v B.side B.window.d_pos B.window.v_pos.le
      (KernelEstimates.cutoff_le_side B) B.Ω B.P B.ξ B.white.toIsWhiteNoise (B.T * st.1.1)
      (B.T * st.1.2) htimes).2.1 (B.radius η • x) (B.radius η • y)
    unfold KernelScale.landscape freeHeight
    exact ((hm.add measurable_const).sub measurable_const).div_const _
  · have he : B.continuousSlice η st = fun _ => 0 := by
      funext ω
      rw [KernelScale.continuousSlice, ite_eq_right ht]
    rw [he]
    exact measurable_const

end KPZ
