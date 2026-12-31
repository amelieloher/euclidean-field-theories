module

public import KPZ.Proofs.Sec11.Derivative.KernelShift
import KPZ.Proofs.Sec11.Derivative.CompactComparison
import KPZ.Proofs.Sec11.Derivative.Scales
import KPZ.Proofs.Sanity

/-! # Uniform convergence to zero of the microscopic shift error -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

/-- At fixed terminal position the normalized free-height difference in Step 3
of the paper converges to zero in probability, uniformly on each compact set
of starting positions. -/
public theorem free_shift_uniform_tendsto
    {η : Mollifier} {Cw : ℝ} (hCw : 1 ≤ Cw) (hbox : PeriodicBoxBounds.Stmt)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {S : ℕ → StationaryScale η Cw}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (hS : StrongLimitAlong P Z S)
    (st : OrderedTimes) (y : Plane) {K : Set Plane} (hK : IsCompact K) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => (S n).P {ω | ∃ x ∈ K,
      e < |guardedFreeAxis (S n).toKernelScale η st 1 true y ω ((S n).radius η • x) -
        guardedFreeAxis (S n).toKernelScale η st 0 false x ω ((S n).radius η • y)| /
          (S n).size η (S n).T}) atTop (𝓝 0) := by
  let S' := fun n => (S n).toKernelScale
  let read (f : KernelSlice) : Height :=
    f.comp ⟨fun x => (x, y), continuous_id.prodMk continuous_const⟩
  have hread : Continuous read := ContinuousMap.continuous_precomp _
  let U (a : ℝ) (n : ℕ) (ω : (S n).Ω) := read (guardedTranslatedSlice (S' n) η st a ω)
  have hU (a : ℝ) : TendstoInDistribution (U a) atTop
      (fun ω => read (kernelSlice (Z ω).1 st)) (fun n => (S n).P) P :=
    (tendsto_guardedTranslatedSlice hS st a).continuous_comp hread
  have ht := (time_mul_tendsto hS.1 (sub_pos.mpr st.2)).eventually_ge_atTop (2 : ℝ)
  have hE : ∀ᶠ n in atTop, ∀ (ω : (S n).Ω) (x : Plane), dist (U 1 n ω x) (U 0 n ω x) =
      |guardedFreeAxis (S' n) η st 1 true y ω ((S' n).radius η • x) -
        guardedFreeAxis (S' n) η st 0 false x ω ((S' n).radius η • y)| /
          (S' n).size η (S' n).T := by
    filter_upwards [ht] with n hn ω x
    have hg : 2 ≤ (S' n).T * (st.1.2 - st.1.1) := hn
    have hA : 0 < (S' n).size η (S' n).T := zero_lt_one.trans_le
      (one_le_twoEndedGrowthSize η (S n).v (S n).Pp (S n).d (S n).ξp (S n).T)
    simp only [U, guardedTranslatedSlice_of_guard _ _ _ _ hg, read, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, translatedSlice, guardedFreeAxis, ite_eq_left hg, axisEndpoints,
      Bool.false_eq_true, ite_false, ite_true, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right,
      abs_div, abs_of_nonneg hA.le]
  have hpoint (x : Plane) (_hx : x ∈ K) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => (S n).P {ω | ε < dist (U 1 n ω x) (U 0 n ω x)}) atTop (𝓝 0) := by
    apply (free_shift_pointwise_tendsto hCw hbox hG hS st x y hε).congr'
    filter_upwards [hE] with n hn
    simp_rw [hn, S']
  apply (measure_uniform_error_tendsto (hU 1) (hU 0) hK hpoint he).congr'
  filter_upwards [hE] with n hn
  simp_rw [hn, S']

end KPZ.DerivativeProof
