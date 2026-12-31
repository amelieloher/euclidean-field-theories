module

public import Phi44Eps.Proofs.S10.LocalLimit.HeatLaw
import Phi44Eps.Proofs.S10.LocalLimit.Midpoint
import Phi44Eps.Proofs.S10.LocalLimit.Pointwise

/-!
# Comparing the heat laws on a unit test

Paper, line 3654. Apply the midpoint estimate only on cells meeting the support
of the test. Their union has bounded volume. Both the sampling error and the
quadrature error decay with the distance of the centre of the test.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LocalLimit

open KernelNorm

private theorem abs_cell_error {A C r : ℝ} (hr : 1 ≤ r) (hA : 0 < A) (hC : 0 < C)
    (hdec : ∀ b z : Space, ‖z - b‖ ≤ 3 →
      Real.exp (-‖z‖) ≤ A * decay b ∧ HasJet (A * decay b) (spaceHeatKernel 1) z)
    (hpoint : ∀ x : Site, |r ^ 3 * smoothingKernel r x - spaceHeatKernel 1 (scaledSite r x)| ≤
      C * r⁻¹ ^ 2 * Real.exp (-‖scaledSite r x‖))
    {b : Space} {q : Space → ℝ} (hq : IsUnitTest b q) (x : Site) :
    |smoothingKernel r x * q (scaledSite r x) -
      ∫ v in cell r x, spaceHeatKernel 1 v * q v| ≤
      ∫ v in cell r x, (closedBall b 3).indicator (fun _ => ((C + 36) * A) * r⁻¹ ^ 2 * decay b) v := by
  let c := scaledSite r x
  let k := spaceHeatKernel 1
  let F (v : Space) := k v * q v
  let M := ((C + 36) * A) * r⁻¹ ^ 2 * decay b
  have hr0 : 0 < r := by linarith
  have hr1 := inv_le_one_of_one_le₀ hr
  have hM : 0 ≤ M := by dsimp [M]; exact mul_nonneg (by positivity) (decay_nonneg _)
  by_cases hb : ‖c - b‖ ≤ 2
  · have hb' (v : Space) (hv : v ∈ closedBall c r⁻¹) : ‖v - b‖ ≤ 3 := by
      have hh := norm_sub_le_norm_sub_add_norm_sub v c b
      have hv' := mem_closedBall_iff_norm.mp hv
      linarith only [hh, hv', hb, hr1]
    have hderiv (v : Space) (hv : v ∈ closedBall c r⁻¹) :
        ‖iteratedFDeriv ℝ 2 F v‖ ≤ 4 * (A * decay b) * 9 :=
      ((hdec b v (hb' v hv)).2.mul smooth_heatLaw_density hq.contDiff (hasJet_unitTest hq v)) 2 le_rfl
    have hmid := abs_midpoint_cell hr0 x (smooth_heatLaw_density.mul hq.contDiff) hderiv
    have hsample : |smoothingKernel r x * q c - r⁻¹ ^ 3 * F c| ≤
        r⁻¹ ^ 3 * (C * r⁻¹ ^ 2 * (A * decay b)) := by
      have he : smoothingKernel r x * q c - r⁻¹ ^ 3 * F c =
          r⁻¹ ^ 3 * ((r ^ 3 * smoothingKernel r x - k c) * q c) := by
        dsimp only [F]
        field_simp
      rw [he, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r⁻¹ ^ 3)]
      have hz := (hdec b c (hb.trans (by norm_num))).1
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ (C * r⁻¹ ^ 2 * Real.exp (-‖c‖)) * 1 := by
            exact mul_le_mul (hpoint x) (unitTest_abs_le hq c) (abs_nonneg _) (by positivity)
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hz (by positivity)
    have hball : cell r x ⊆ closedBall b 3 :=
      fun v hv => mem_closedBall_iff_norm.mpr
        (hb' v (mem_closedBall_iff_norm.mpr (norm_mem_cell hr0 hv)))
    have hh : ∫ v in cell r x, (closedBall b 3).indicator (fun _ => M) v = r⁻¹ ^ 3 * M := by
      rw [setIntegral_congr_fun (measurableSet_cell r x) (fun v hv => indicator_of_mem (hball hv) _),
        setIntegral_const, Measure.real, volume_cell hr0, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    rw [hh]
    have he : smoothingKernel r x * q c - (∫ v in cell r x, F v) =
        (smoothingKernel r x * q c - r⁻¹ ^ 3 * F c) + (r⁻¹ ^ 3 * F c - ∫ v in cell r x, F v) := by ring
    change |smoothingKernel r x * q c - ∫ v in cell r x, F v| ≤ _
    rw [he]
    exact (abs_add_le ..).trans ((add_le_add hsample hmid).trans_eq (by dsimp only [M]; ring))
  · have hq0 : q c = 0 := hq.eq_zero c (by linarith only [lt_of_not_ge hb])
    have hqv (v : Space) (hv : v ∈ cell r x) : k v * q v = 0 := by
      have hh := norm_sub_le_norm_sub_add_norm_sub c v b
      rw [norm_sub_rev c v] at hh
      have h := norm_mem_cell hr0 hv
      rw [hq.eq_zero v (by linarith only [lt_of_not_ge hb, hh, h, hr1]), mul_zero]
    rw [hq0, mul_zero, setIntegral_congr_fun (measurableSet_cell r x) hqv, integral_zero, sub_zero, abs_zero]
    exact integral_nonneg (fun v => indicator_nonneg (fun _ _ => hM) v)

/-- The heat law error on a unit test centred at b, with the decay needed for
the displacement norm. -/
public theorem exists_unitTest_law_error :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1 ≤ r → ∀ (b : Space) (q : Space → ℝ), IsUnitTest b q →
      |(∫ v, q v ∂latticeHeatLaw r) - ∫ v, q v ∂heatLaw| ≤ B * r⁻¹ ^ 2 * decay b := by
  obtain ⟨A, hA, hdec⟩ := exists_decay_envelopes
  obtain ⟨C, hC, hpoint⟩ := exists_scaled_pointwise
  let V := volume.real (closedBall (0 : Space) 3)
  refine ⟨V * ((C + 36) * A), by dsimp [V]; positivity, fun r hr b q hq => ?_⟩
  let instLatticeHeatLaw : IsProbabilityMeasure (latticeHeatLaw r) := probability_latticeHeatLaw r
  let F (v : Space) := spaceHeatKernel 1 v * q v
  let M := ((C + 36) * A) * r⁻¹ ^ 2 * decay b
  let G := (closedBall b 3).indicator (fun _ => M)
  have hqI : Integrable q (latticeHeatLaw r) := Integrable.of_bound hq.contDiff.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun v => unitTest_abs_le hq v)
  have hf : Integrable F := by
    refine integrable_heatKernel.mono' (KernelNorm.continuous_heatKernel.mul hq.contDiff.continuous).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [show F v = spaceHeatKernel 1 v * q v from rfl, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (spaceHeatKernel_nonneg 1 v)]
    exact mul_le_of_le_one_right (spaceHeatKernel_nonneg 1 v) (unitTest_abs_le hq v)
  have hg : Integrable G := (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const (isCompact_closedBall b 3).measure_lt_top.ne)
  have hc : ⋃ x, cell r x = univ := iUnion_cell (one_pos.trans_le hr)
  have hF := hasSum_integral_iUnion (measurableSet_cell r) (disjoint_cell (one_pos.trans_le hr))
    (hf.integrableOn (s := ⋃ x, cell r x))
  have hG := hasSum_integral_iUnion (measurableSet_cell r) (disjoint_cell (one_pos.trans_le hr))
    (hg.integrableOn (s := ⋃ x, cell r x))
  rw [hc, setIntegral_univ] at hF hG
  rw [integral_heatLaw_eq]
  let E (x : Site) := smoothingKernel r x * q (scaledSite r x) - ∫ v in cell r x, F v
  have hE := (hasSum_latticeHeatLaw r hqI).sub hF
  have hb (x : Site) : ‖E x‖ ≤ ∫ v in cell r x, G v :=
    abs_cell_error hr hA hC hdec (hpoint r hr) hq x
  have hn := hG.summable.of_nonneg_of_le (fun x => norm_nonneg (E x)) hb
  change |(∫ v, q v ∂latticeHeatLaw r) - ∫ v, F v| ≤ _
  rw [← hE.tsum_eq, ← Real.norm_eq_abs]
  refine ((norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hb hG.summable).trans_eq hG.tsum_eq)).trans_eq ?_
  dsimp only [G]
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
    Measure.real, Measure.addHaar_closedBall_center volume b 3]
  dsimp only [V, M, Measure.real]
  ring

end Phi44Eps.Proofs.LocalLimit
