module

public import KPZ.Proofs.Sec11.Derivative.Parabolic
import KPZ.Proofs.Sec11.Derivative.Modulus
import KPZ.Proofs.Sec11.Derivative.UniformShift
import KPZ.Proofs.Sec11.Derivative.Scales
import KPZ.Proofs.Sanity

/-! # Local oscillation and tightness of the observed rates -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

/-- The prelimit loss in the disk observation. -/
@[expose] public noncomputable def diskRate {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) (d : DerivativeDisk) (ω : S.Ω) : Height :=
  spatialRate d.endpoint (S.toKernelScale.continuousSlice η d.times ω)
    (S.heightSlice d.times.1.1 ω) (S.heightSlice d.times.1.2 ω)

/-- The prelimit loss with the microscopic time shift of the free kernel. -/
@[expose] public noncomputable def shiftedDiskRate {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) (d : DerivativeDisk) (ω : S.Ω) : Height :=
  spatialRate d.endpoint (guardedTranslatedSlice S.toKernelScale η d.times 1 ω)
    (S.heightSlice d.times.1.1 ω) (S.heightSlice d.times.1.2 ω)

/-- The attained minimum of the unshifted prelimit loss. -/
@[expose] public noncomputable def diskMinimum {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) (d : DerivativeDisk) (ω : S.Ω) : ℝ :=
  sliceMinimum d (S.toKernelScale.continuousSlice η d.times ω)
    (S.heightSlice d.times.1.1 ω) (S.heightSlice d.times.1.2 ω)

/-- The attained prelimit minimum gives both a lower bound everywhere on the
closed disk and a minimizing point. -/
public theorem diskMinimum_isLeast {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) (d : DerivativeDisk) (ω : S.Ω) :
    IsLeast (diskRate S d ω '' Metric.closedBall d.center d.radius) (diskMinimum S d ω) :=
  ((isCompact_closedBall _ _).image (diskRate S d ω).continuous).isLeast_sInf
    (Nonempty.image _ ⟨d.center, Metric.mem_closedBall_self d.radius_pos.le⟩)

variable {η : Mollifier} {Cw : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Z : Ω → Landscape × LimitHeight} {S : ℕ → StationaryScale η Cw}

/-- The compact prelimit minima are tight. -/
public theorem eventually_diskMinimum_bounded (hS : StrongLimitAlong P Z S) (d : DerivativeDisk)
    {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ B > 0, ∀ᶠ n in atTop, (S n).P {ω | B < |diskMinimum (S n) d ω|} < p := by
  let f (z : (Fin 0 → KernelSlice) × (Fin 0 → Height) × (Fin 1 → ℝ)) := z.2.2 0
  have hf : Continuous f := (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
  exact eventually_scalar_bound
    ((tendsto_sliceMinima hS Fin.elim0 Fin.elim0 (fun _ => d)).continuous_comp hf) hp

/-- Local oscillation of the unshifted prelimit rate is bounded in probability. -/
public theorem eventually_diskRate_oscillation (hS : StrongLimitAlong P Z S) (d : DerivativeDisk)
    {K : Set Plane} (hK : IsCompact K) {e : ℝ} (he : 0 < e) {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ ρ > 0, ∀ᶠ n in atTop, (S n).P {ω | ∃ x ∈ K, ∃ y ∈ K,
      dist x y ≤ ρ ∧ e ≤ |diskRate (S n) d ω x - diskRate (S n) d ω y|} < p := by
  simpa only [Real.dist_eq, diskRate] using eventually_measure_large_oscillation_lt
    (tendsto_spatialRate hS d) hK he hp

/-- The difference between the two prelimit rates tends to zero locally uniformly
in probability, since only the free kernel was shifted. -/
public theorem diskRate_shift_tendsto (hCw : 1 ≤ Cw) (hbox : PeriodicBoxBounds.Stmt)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    (hS : StrongLimitAlong P Z S) (d : DerivativeDisk) {K : Set Plane} (hK : IsCompact K)
    {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => (S n).P {ω | ∃ x ∈ K,
      e < |shiftedDiskRate (S n) d ω x - diskRate (S n) d ω x|}) atTop (𝓝 0) := by
  apply (free_shift_uniform_tendsto hCw hbox hG hS d.times d.endpoint hK he).congr'
  filter_upwards [(time_mul_tendsto hS.1 (sub_pos.mpr d.times.2)).eventually_ge_atTop (2 : ℝ)]
    with n hn
  have hA : 0 < (S n).size η (S n).T := by
    exact zero_lt_one.trans_le (one_le_twoEndedGrowthSize η (S n).v
      (S n).Pp (S n).d (S n).ξp (S n).T)
  congr 1
  ext ω
  simp only [shiftedDiskRate, diskRate, spatialRate, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [continuousSlice_eq_translated _ η d.times hn,
    guardedTranslatedSlice_of_guard _ _ _ _ hn]
  simp only [translatedSlice, ContinuousMap.coe_mk, guardedFreeAxis, ite_eq_left hn,
    axisEndpoints, Bool.false_eq_true, ite_false, ite_true]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  conv_lhs =>
    arg 2
    rw [← abs_of_nonneg hA.le, ← abs_div, ← abs_neg (_ / _), ← neg_div]
  ring_nf

end KPZ.DerivativeProof
