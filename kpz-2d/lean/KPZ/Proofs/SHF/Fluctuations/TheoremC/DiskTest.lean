module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Proofs.SHF.Transfer.Basic
public import KPZ.Proofs.SHF.Transfer.Limits
import KPZ.Proofs.SHF.KernelLimit.All
import KPZ.Proofs.SHF.KernelLimit.TestsMean
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Upper
import KPZ.Proofs.Common.GaussianKernels

/-!
# The masses of disks, for the equation and in the limit

Tools for the proof of Theorem C(e) (`paper-shf/sections/06-fluctuations.tex:150-178`).
`leftDisk r = B_r × ℝ²` and `rightDisk r = ℝ² × B_r`; their indicators are integrable tests
(`leftTest`, `rightTest`), so by Lemma 2.3(b) (`kernelLimit_partTests`) the masses
`𝒵^{(k)}_{0,T}(B_r × ℝ²)` converge in law to `Z_{0,T}(B_r × ℝ²)` (`lawConv_leftDisk`). The
logarithm of the mass of a disk is `D_T(q) + log(πq²)` (`diskLog_eq`), and the disk masses of a
dilation are those of the flow on the dilated disk (`dilate_leftDisk`, `dilate_rightDisk`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZ.SHF.PartEProof

/-- `B_r × ℝ²`. -/
@[expose] def leftDisk (r : ℝ) : Set (Plane × Plane) := Metric.closedBall (0 : Plane) r ×ˢ univ

/-- `ℝ² × B_r`. -/
@[expose] def rightDisk (r : ℝ) : Set (Plane × Plane) := univ ×ˢ Metric.closedBall (0 : Plane) r

theorem measurableSet_leftDisk (r : ℝ) : MeasurableSet (leftDisk r) :=
  measurableSet_closedBall.prod MeasurableSet.univ

theorem measurableSet_rightDisk (r : ℝ) : MeasurableSet (rightDisk r) :=
  MeasurableSet.univ.prod measurableSet_closedBall

theorem lintegral_leftDisk_heat {T : ℝ} (hT : 0 < T) (r : ℝ) :
    ∫⁻ z : Plane × Plane, (leftDisk r).indicator 1 z * ENNReal.ofReal (heatKernel T (z.2 - z.1)) =
      volume (Metric.closedBall (0 : Plane) r) := by
  have hm : Measurable fun z : Plane × Plane =>
      (leftDisk r).indicator 1 z * ENNReal.ofReal (heatKernel T (z.2 - z.1)) :=
    (measurable_one.indicator (measurableSet_leftDisk r)).mul (by unfold heatKernel; fun_prop)
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hin : ∀ x : Plane, ∫⁻ y : Plane, (leftDisk r).indicator 1 (x, y) *
      ENNReal.ofReal (heatKernel T ((x, y).2 - (x, y).1)) =
      (Metric.closedBall (0 : Plane) r).indicator 1 x := by
    intro x
    have he : ∀ y : Plane, (leftDisk r).indicator (1 : Plane × Plane → ℝ≥0∞) (x, y) =
        (Metric.closedBall (0 : Plane) r).indicator 1 x := fun y => by
      by_cases hx : x ∈ Metric.closedBall (0 : Plane) r <;> simp [leftDisk, hx]
    simp_rw [he]
    rw [lintegral_const_mul _ (by unfold heatKernel; fun_prop),
      lintegral_heatKernel_sub_right hT, mul_one]
  simp_rw [hin]
  exact lintegral_indicator_one measurableSet_closedBall

theorem lintegral_rightDisk_heat {T : ℝ} (hT : 0 < T) (r : ℝ) :
    ∫⁻ z : Plane × Plane, (rightDisk r).indicator 1 z * ENNReal.ofReal (heatKernel T (z.2 - z.1)) =
      volume (Metric.closedBall (0 : Plane) r) := by
  have hm : Measurable fun z : Plane × Plane =>
      (rightDisk r).indicator 1 z * ENNReal.ofReal (heatKernel T (z.2 - z.1)) :=
    (measurable_one.indicator (measurableSet_rightDisk r)).mul (by unfold heatKernel; fun_prop)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable]
  have hin : ∀ y : Plane, ∫⁻ x : Plane, (rightDisk r).indicator 1 (x, y) *
      ENNReal.ofReal (heatKernel T ((x, y).2 - (x, y).1)) =
      (Metric.closedBall (0 : Plane) r).indicator 1 y := by
    intro y
    have he : ∀ x : Plane, (rightDisk r).indicator (1 : Plane × Plane → ℝ≥0∞) (x, y) =
        (Metric.closedBall (0 : Plane) r).indicator 1 y := fun x => by
      by_cases hy : y ∈ Metric.closedBall (0 : Plane) r <;> simp [rightDisk, hy]
    simp_rw [he]
    rw [lintegral_const_mul _ (by unfold heatKernel; fun_prop),
      lintegral_heatKernel_sub_left hT, mul_one]
  simp_rw [hin]
  exact lintegral_indicator_one measurableSet_closedBall

/-- The integrable test `1_{B_r × ℝ²}` at the times `(0, T)`. -/
@[expose] noncomputable def leftTest {T : ℝ} (hT : 0 < T) (r : ℝ) : IntegrableTest :=
  ⟨(0, T, (leftDisk r).indicator 1), hT, measurable_one.indicator (measurableSet_leftDisk r), by
    dsimp only
    rw [sub_zero, lintegral_leftDisk_heat hT]
    exact measure_closedBall_lt_top⟩

/-- The integrable test `1_{ℝ² × B_r}` at the times `(0, T)`. -/
@[expose] noncomputable def rightTest {T : ℝ} (hT : 0 < T) (r : ℝ) : IntegrableTest :=
  ⟨(0, T, (rightDisk r).indicator 1), hT, measurable_one.indicator (measurableSet_rightDisk r), by
    dsimp only
    rw [sub_zero, lintegral_rightDisk_heat hT]
    exact measure_closedBall_lt_top⟩

theorem testValue_leftTest {Ω : Type*} (Z : Flow Ω) {T : ℝ} (hT : 0 < T) (r : ℝ) (ω : Ω) :
    integrableTestValue Z (leftTest hT r) ω = (Z 0 T ω (leftDisk r)).toReal := by
  simp only [integrableTestValue, leftTest, lintegral_indicator_one (measurableSet_leftDisk r)]

theorem testValue_rightTest {Ω : Type*} (Z : Flow Ω) {T : ℝ} (hT : 0 < T) (r : ℝ) (ω : Ω) :
    integrableTestValue Z (rightTest hT r) ω = (Z 0 T ω (rightDisk r)).toReal := by
  simp only [integrableTestValue, rightTest, lintegral_indicator_one (measurableSet_rightDisk r)]

/-- `∫ 𝒰_q(x) μ(dx, dy) = (πq²)⁻¹ μ(B_q × ℝ²)`. -/
theorem lintegral_uniformDisk_eq (μ : Measure (Plane × Plane)) (q : ℝ) :
    ∫⁻ z, ENNReal.ofReal (uniformDisk q z.1) ∂μ =
      ENNReal.ofReal (Real.pi * q ^ 2)⁻¹ * μ (leftDisk q) := by
  have he : (fun z : Plane × Plane => ENNReal.ofReal (uniformDisk q z.1)) =
      (leftDisk q).indicator fun _ => ENNReal.ofReal (Real.pi * q ^ 2)⁻¹ := by
    funext z
    by_cases hz : z.1 ∈ Metric.closedBall (0 : Plane) q <;>
      simp [uniformDisk, leftDisk, hz, Set.indicator]
  rw [he, lintegral_indicator_const (measurableSet_leftDisk q)]

/-- **`D_T(q) = log Z_{0,T}(B_q × ℝ²) - log(πq²)`** where the mass is positive. -/
theorem diskLog_eq {Ω : Type*} (Z : Flow Ω) {T q : ℝ} (hq : 0 < q) (ω : Ω)
    (hpos : 0 < (Z 0 T ω (leftDisk q)).toReal) :
    diskLog Z T q ω = Real.log (Z 0 T ω (leftDisk q)).toReal - Real.log (Real.pi * q ^ 2) := by
  unfold diskLog
  rw [lintegral_uniformDisk_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Real.log_mul (inv_ne_zero (by positivity)) hpos.ne', Real.log_inv]
  ring

section Equation

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The masses of the disks for the equation are almost surely positive and finite. -/
theorem ae_leftDisk_pos (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T q : ℝ}
    (hT : 0 < T) (hq : 0 < q) :
    ∀ᵐ ω ∂P, 0 < (kernelFlow η d v ξ 0 T ω (leftDisk q)).toReal := by
  filter_upwards [DiskMassProof.ae_disk_lt_top η hξ hd hv hT hq] with ω h
  have hp := DiskMassProof.disk_pos η hξ hd hv hT hq ω
  rw [lintegral_uniformDisk_eq] at h hp
  have hc : ENNReal.ofReal (Real.pi * q ^ 2)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.2 (by positivity)
  refine ENNReal.toReal_pos (fun h0 => by simp [h0] at hp) (fun ht => ?_)
  rw [ht, ENNReal.mul_top hc] at h
  exact lt_irrefl _ h

theorem measurable_leftDisk (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ}
    (hT : 0 < T) (r : ℝ) :
    Measurable fun ω => (kernelFlow η d v ξ 0 T ω (leftDisk r)).toReal := by
  have h := measurable_lintegral_kernelFlow η hξ hd hv hT
    (measurable_one.indicator (measurableSet_leftDisk r))
  simp only [lintegral_indicator_one (measurableSet_leftDisk r)] at h
  exact ENNReal.measurable_toReal.comp h

/-- **The logarithm of the mass of a disk for the equation**:
`log 𝒵_{0,T}(B_{d√T} × ℝ²) - log T = D_T(d√T) + log(πd²)`, almost surely. -/
theorem ae_log_leftDisk (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T a : ℝ}
    (hT : 0 < T) (ha : 0 < a) :
    ∀ᵐ ω ∂P, Real.log (kernelFlow η d v ξ 0 T ω (leftDisk (a * Real.sqrt T))).toReal -
        Real.log T = diskLog (kernelFlow η d v ξ) T (a * Real.sqrt T) ω +
          Real.log (Real.pi * a ^ 2) := by
  have hq : 0 < a * Real.sqrt T := mul_pos ha (Real.sqrt_pos.2 hT)
  filter_upwards [ae_leftDisk_pos η hξ hd hv hT hq] with ω hω
  rw [diskLog_eq _ hq ω hω, mul_pow, Real.sq_sqrt hT.le, ← mul_assoc,
    Real.log_mul (by positivity) hT.ne']
  ring

end Equation

/-- **The masses of the disks of a dilation.** -/
theorem dilate_leftDisk {Ω : Type*} (Z₀ : Flow Ω) {R : ℝ} (hR : 0 < R) (r : ℝ) (ω : Ω) :
    dilate R Z₀ 0 1 ω (leftDisk r) =
      ENNReal.ofReal (R ^ 2) * Z₀ 0 (1 / R ^ 2) ω (leftDisk (r / R)) := by
  have hφ : Measurable fun z : Plane × Plane => (R • z.1, R • z.2) := by fun_prop
  simp only [dilate, zero_div]
  rw [Measure.smul_apply, Measure.map_apply hφ (measurableSet_leftDisk r), smul_eq_mul]
  congr 2
  ext z
  simp only [leftDisk, mem_preimage, mem_prod, Metric.mem_closedBall, dist_zero_right,
    mem_univ, and_true, norm_smul, Real.norm_eq_abs, abs_of_pos hR, le_div_iff₀ hR]
  rw [mul_comm]

theorem dilate_rightDisk {Ω : Type*} (Z₀ : Flow Ω) {R : ℝ} (hR : 0 < R) (r : ℝ) (ω : Ω) :
    dilate R Z₀ 0 1 ω (rightDisk r) =
      ENNReal.ofReal (R ^ 2) * Z₀ 0 (1 / R ^ 2) ω (rightDisk (r / R)) := by
  have hφ : Measurable fun z : Plane × Plane => (R • z.1, R • z.2) := by fun_prop
  simp only [dilate, zero_div]
  rw [Measure.smul_apply, Measure.map_apply hφ (measurableSet_rightDisk r), smul_eq_mul]
  congr 2
  ext z
  simp only [rightDisk, mem_preimage, mem_prod, Metric.mem_closedBall, dist_zero_right,
    mem_univ, true_and, norm_smul, Real.norm_eq_abs, abs_of_pos hR, le_div_iff₀ hR]
  rw [mul_comm]

/-- The masses of the disks of a random flow are measurable. -/
theorem measurable_flow_disk {Ω : Type*} [MeasurableSpace Ω] {Z : Flow Ω} (hZ : IsRandomFlow Z)
    (s t : ℝ) {S : Set (Plane × Plane)} (hS : MeasurableSet S) :
    Measurable fun ω => (Z s t ω S).toReal :=
  ENNReal.measurable_toReal.comp ((Measure.measurable_coe hS).comp (hZ.measurable s t))

/-- **The masses of the disks converge in law** (Lemma 2.3(b)). -/
theorem lawConv_leftDisk {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω}
    (h : Transfer.RefSeqLimit η v N P Z₀) {T : ℝ} (hT : 0 < T) (r : ℝ) :
    Transfer.LawConv N.P
      (fun k ω => (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k) 0 T ω (leftDisk r)).toReal) P
      (fun ω => (Z₀ 0 T ω (leftDisk r)).toReal) := by
  have h1 := kernelLimit_partTests η v h.1 h.2.1 N Ω P Z₀ h.2.2.1 h.2.2.2 1
    (fun _ => leftTest hT r)
  have h2 := (Transfer.LawConv.of_tendstoInDistribution h1).comp (continuous_apply (0 : Fin 1))
  simpa only [testValue_leftTest] using h2

end KPZ.SHF.PartEProof
