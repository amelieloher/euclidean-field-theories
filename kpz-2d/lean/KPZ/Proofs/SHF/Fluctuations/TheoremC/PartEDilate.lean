module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.DiskTest
import KPZ.Proofs.SHF.Fluctuations.TheoremC.DiskSymm

/-!
# Theorem C(e): the masses of disks for a dilated limit point

For `Z = dilate R Z₀` and `T = 1/R²`: `log Z_{0,1}(B_d × ℝ²) = log(R² Z₀_{0,T}(B_{d√T} × ℝ²))`
(`log_dilate_left`), the same for `ℝ² × B_d`, and the two have the same law
(`map_dilate_left_eq`, the first clause of Theorem C(e), `06-fluctuations.tex:178`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZ.SHF.PartEProof

theorem div_eq_mul_sqrt {R : ℝ} (hR : 0 < R) (d : ℝ) : d / R = d * Real.sqrt (1 / R ^ 2) := by
  rw [one_div, Real.sqrt_inv, Real.sqrt_sq hR.le, div_eq_mul_inv]

theorem log_dilate_left {Ω : Type*} (Z₀ : Flow Ω) {R : ℝ} (hR : 0 < R) (d : ℝ) (ω : Ω) :
    Real.log (dilate R Z₀ 0 1 ω (Metric.closedBall (0 : Plane) d ×ˢ Set.univ)).toReal =
      Real.log (R ^ 2 *
        (Z₀ 0 (1 / R ^ 2) ω (leftDisk (d * Real.sqrt (1 / R ^ 2)))).toReal) := by
  have h := dilate_leftDisk Z₀ hR d ω
  simp only [leftDisk] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), div_eq_mul_sqrt hR]
  rfl

theorem log_dilate_right {Ω : Type*} (Z₀ : Flow Ω) {R : ℝ} (hR : 0 < R) (d : ℝ) (ω : Ω) :
    Real.log (dilate R Z₀ 0 1 ω (Set.univ ×ˢ Metric.closedBall (0 : Plane) d)).toReal =
      Real.log (R ^ 2 *
        (Z₀ 0 (1 / R ^ 2) ω (rightDisk (d * Real.sqrt (1 / R ^ 2)))).toReal) := by
  have h := dilate_rightDisk Z₀ hR d ω
  simp only [rightDisk] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), div_eq_mul_sqrt hR]
  rfl

/-- **The two ends have the same law** (the first clause of Theorem C(e)). -/
theorem map_dilate_left_eq {η : Mollifier} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀) {R : ℝ} (hR : 0 < R)
    (d : ℝ) :
    P.map (fun ω =>
      Real.log (dilate R Z₀ 0 1 ω (Metric.closedBall (0 : Plane) d ×ˢ Set.univ)).toReal) =
    P.map (fun ω =>
      Real.log (dilate R Z₀ 0 1 ω (Set.univ ×ˢ Metric.closedBall (0 : Plane) d)).toReal) := by
  obtain ⟨vs, N, hN⟩ := Transfer.exists_refSeqLimit hZ₀
  set r := d * Real.sqrt (1 / R ^ 2)
  have hT : 0 < 1 / R ^ 2 := by positivity
  have hg : Measurable fun m : ℝ => Real.log (R ^ 2 * m) :=
    Real.measurable_log.comp (measurable_const.mul measurable_id)
  have hl := measurable_flow_disk hN.2.2.1 0 (1 / R ^ 2) (measurableSet_leftDisk r)
  have hr := measurable_flow_disk hN.2.2.1 0 (1 / R ^ 2) (measurableSet_rightDisk r)
  simp_rw [log_dilate_left Z₀ hR d, log_dilate_right Z₀ hR d]
  have e1 : (fun ω => Real.log (R ^ 2 * (Z₀ 0 (1 / R ^ 2) ω (leftDisk r)).toReal)) =
      (fun m : ℝ => Real.log (R ^ 2 * m)) ∘ fun ω => (Z₀ 0 (1 / R ^ 2) ω (leftDisk r)).toReal :=
    rfl
  have e2 : (fun ω => Real.log (R ^ 2 * (Z₀ 0 (1 / R ^ 2) ω (rightDisk r)).toReal)) =
      (fun m : ℝ => Real.log (R ^ 2 * m)) ∘ fun ω => (Z₀ 0 (1 / R ^ 2) ω (rightDisk r)).toReal :=
    rfl
  rw [e1, e2, ← Measure.map_map hg hl, ← Measure.map_map hg hr, map_leftDisk_eq hN hT r]

end KPZ.SHF.PartEProof
