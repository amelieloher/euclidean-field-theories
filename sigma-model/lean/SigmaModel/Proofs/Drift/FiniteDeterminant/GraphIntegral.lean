module

public import SigmaModel.Proofs.Drift.TorusIntegrals.Chart
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Localized one-spin graph integral for DriftFiniteDeterminant

L2195, L2217, L2243. The cap omitted from the local computation
has a strictly positive chord action.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftFiniteDet

open DriftTorus

noncomputable section

variable {n : ℕ} (e : Sph n)

@[expose] def spinMass (t : ℝ) : ℝ :=
  ∫ q : Sph n, Real.exp (-(1 - inner ℝ (e : Amb n) (q : Amb n)) / t) ∂sphUnif n

@[expose] def graphMass : ℝ := (((volume : Measure (Amb n)).toSphere univ)⁻¹).toReal

theorem graphMass_pos (hn : 0 < n) : 0 < graphMass (n := n) := by
  unfold graphMass
  rw [ENNReal.toReal_inv]
  exact inv_pos.mpr (ENNReal.toReal_pos (sphere_measure_ne_zero hn) (measure_ne_top _ _))

def capTest (t : ℝ) (q : Amb n) : ℝ :=
  if Real.sqrt (15/16) ≤ inner ℝ (e : Amb n) q then
    Real.exp (-(1 - inner ℝ (e : Amb n) q) / t) else 0

@[expose] def capMass (t : ℝ) : ℝ := ∫ q : Sph n, capTest e t q ∂sphUnif n

@[expose] def localGraph (t : ℝ) (z : Bg.SpinTangent e) : ℝ :=
  if ‖z‖ ^ 2 ≤ 1/16 then
    (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ * Real.exp (-(1 - Real.sqrt (1 - ‖z‖ ^ 2)) / t)
  else 0

private theorem measurable_capTest (t : ℝ) : Measurable (capTest e t) := by
  unfold capTest
  exact Measurable.ite (measurableSet_le measurable_const
    (continuous_const.inner continuous_id).measurable) (by fun_prop) measurable_const

theorem cap_tail (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    |spinMass e t - capMass e t| ≤ Real.exp (-(1 - Real.sqrt (15/16)) / t) := by
  let μ := sphUnif n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_sphUnif hn
  let f (q : Sph n) := Real.exp (-(1 - inner ℝ (e : Amb n) (q : Amb n)) / t)
  let g (q : Sph n) := capTest e t q
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hfi := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f) (μ := μ)
  have hg : Integrable g μ := by
    refine hfi.mono' ((measurable_capTest e t).comp measurable_subtype_coe).aestronglyMeasurable ?_
    exact Eventually.of_forall fun q => by
      unfold g capTest
      split_ifs
      · exact (Real.norm_of_nonneg (Real.exp_pos _).le).le
      · simp [f]
        positivity
  change |(∫ q, f q ∂μ) - ∫ q, g q ∂μ| ≤ _
  rw [← integral_sub hfi hg, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun q => f q - g q)
    (C := Real.exp (-(1 - Real.sqrt (15/16)) / t)) ?_
  · simpa only [probReal_univ, mul_one] using h
  · refine Eventually.of_forall fun q => ?_
    unfold g capTest
    split_ifs with hq
    · change ‖f q - f q‖ ≤ _
      rw [sub_self, norm_zero]
      positivity
    · rw [sub_zero, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (by linarith) ht.le

private theorem capTest_graph (t : ℝ) (z : Bg.SpinTangent e) :
    capTest e t (Bg.spinGraphChart e z) =
      if ‖z‖ ^ 2 ≤ 1/16 then Real.exp (-(1 - Real.sqrt (1 - ‖z‖ ^ 2)) / t) else 0 := by
  have hi : inner ℝ (e : Amb n) (Bg.spinGraphChart e z) = Real.sqrt (1 - ‖z‖ ^ 2) := by
    simp [Bg.spinGraphChart, inner_add_right, real_inner_smul_right,
      tangent_inner_zero]
  unfold capTest
  rw [hi]
  have hiff : Real.sqrt (15/16 : ℝ) ≤ Real.sqrt (1 - ‖z‖ ^ 2) ↔ ‖z‖ ^ 2 ≤ 1/16 := by
    constructor
    · intro h
      have hp : 0 < Real.sqrt (15/16 : ℝ) := Real.sqrt_pos_of_pos (by norm_num)
      have hs : 0 ≤ 1 - ‖z‖ ^ 2 := Real.sqrt_pos.1 (hp.trans_le h) |>.le
      have hsq := pow_le_pow_left₀ hp.le h 2
      rw [Real.sq_sqrt (by norm_num : 0 ≤ (15/16 : ℝ)), Real.sq_sqrt hs] at hsq
      linarith
    · intro h
      apply Real.sqrt_le_sqrt
      linarith
  simp only [hiff]

theorem cap_graph (hn : 0 < n) (t : ℝ) :
    capMass e t = graphMass (n := n) * ∫ z : Bg.SpinTangent e, localGraph e t z := by
  let H := {q : Sph n | 0 < inner ℝ (e : Amb n) (q : Amb n)}
  let ω := ((volume : Measure (Amb n)).toSphere univ)⁻¹
  let μ := (volume : Measure (Bg.SpinTangent e)).restrict (Metric.ball 0 1)
  let D (z : Bg.SpinTangent e) := ω * ENNReal.ofReal (Real.sqrt (1 - ‖z‖^2))⁻¹
  have hD : Measurable D := by dsimp [D]; fun_prop
  have hDtop (z : Bg.SpinTangent e) : D z < ∞ :=
    lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
      (sphere_measure_ne_zero hn)) ENNReal.ofReal_ne_top)
  have hH : MeasurableSet H := measurableSet_lt measurable_const
    ((continuous_const.inner continuous_subtype_val).measurable)
  have hloc : capMass e t = ∫ q in H, capTest e t (q : Amb n) ∂sphUnif n := by
    unfold capMass
    rw [← integral_indicator hH]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    by_cases h : q ∈ H
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      unfold capTest
      have hp : ¬ Real.sqrt (15/16 : ℝ) ≤ inner ℝ (e : Amb n) (q : Amb n) := by
        intro hc
        exact h ((Real.sqrt_pos_of_pos (by norm_num : 0 < (15/16 : ℝ))).trans_le hc)
      simp only [ite_eq_right hp]
  rw [hloc, ← integral_map measurable_subtype_coe.aemeasurable
    (measurable_capTest e t).aestronglyMeasurable, Bg.SphereGraphArea.map_restrict_graph,
    integral_map (Bg.SphereGraphArea.continuous_spinGraphChart e).measurable.aemeasurable
      (measurable_capTest e t).aestronglyMeasurable]
  change (∫ z, capTest e t (Bg.spinGraphChart e z) ∂μ.withDensity D) = _
  rw [integral_withDensity_eq_integral_toReal_smul hD (Eventually.of_forall hDtop),
    ← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : ‖z‖^2 ≤ 1/16
  · have hball : z ∈ Metric.ball (0 : Bg.SpinTangent e) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg z]
    rw [indicator_of_mem hball, capTest_graph, ite_eq_left hz, localGraph, ite_eq_left hz]
    simp only [D, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      smul_eq_mul, graphMass, ω]
    ring
  · rw [localGraph, ite_eq_right hz, mul_zero]
    by_cases hball : z ∈ Metric.ball (0 : Bg.SpinTangent e) 1
    · rw [indicator_of_mem hball, capTest_graph, ite_eq_right hz, smul_zero]
    · exact indicator_of_notMem hball _

end

end SigmaModel.DriftFiniteDet
