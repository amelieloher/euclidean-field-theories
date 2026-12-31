module

public import Phi44Eps.Statements.Foundations.FndA.Calculus
import Phi44Eps.Proofs.Foundations.Integrals.RotationInvariant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Homogeneous measures on `ℝ³` that are invariant under rotations

Background A1 (`Phi44Eps.HomogeneousMeasure.Stmt`), paper line 3892. The measure `ρ` has no atom at the origin, since `ρ{0} = 2^a ρ{0}`. By homogeneity
`ρ(B_r) = r^a ρ(B_1)`, and by polar coordinates the measure `c|x|^{a-3}dx` gives `B_r` the mass `3|B_1| c r^a/a`. With `c = aρ(B_1)/(3|B_1|)` the two invariant measures
agree on centred balls, so they are equal (`RotationInvariant.ext_of_closedBall`).
-/

public section

open MeasureTheory Set Metric

namespace Phi44Eps.Proofs

namespace HomogeneousMeasure

/-- The density `c|x|^{a-3}`. -/
private noncomputable def density (a c : ℝ) : Measure Space := volume.withDensity fun x => ENNReal.ofReal (c * ‖x‖ ^ (a - 3))

private theorem map_density (a c : ℝ) (U : Space ≃ₗᵢ[ℝ] Space) : (density a c).map U = density a c := by
  ext B hB
  have hU : Measurable U := U.continuous.measurable
  have h := U.measurePreserving.setLIntegral_comp_preimage hB (f := fun x : Space => ENNReal.ofReal (c * ‖x‖ ^ (a - 3))) (by fun_prop)
  simp only [LinearIsometryEquiv.norm_map] at h
  rw [Measure.map_apply hU hB, density, withDensity_apply _ (hU hB), withDensity_apply _ hB, h]

/-- The mass of a centred ball, by polar coordinates. -/
private theorem density_closedBall {a c r : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hr : 0 < r) :
    density a c (closedBall 0 r) = ENNReal.ofReal (3 * (volume : Measure Space).real (ball 0 1) * (c * (r ^ a / a))) := by
  set f : ℝ → ℝ := (Iic r).indicator fun y => c * y ^ (a - 3) with hf
  have hdim : Module.finrank ℝ Space = 3 := by simp
  have e1 : ∀ y ∈ Ioi (0 : ℝ), y ^ (Module.finrank ℝ Space - 1) • f y = (Ioc 0 r).indicator (fun y => c * y ^ (a - 1)) y := fun y hy => by
    have hy' : (0 : ℝ) < y := hy
    by_cases h : y ≤ r
    · rw [hf, indicator_of_mem (mem_Iic.2 h), indicator_of_mem (mem_Ioc.2 ⟨hy', h⟩), hdim, smul_eq_mul, mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hy']
      congr 2
      norm_num
      ring
    · rw [hf, indicator_of_notMem (by simpa using h), indicator_of_notMem (fun h' => h h'.2), smul_zero]
  have hint : IntegrableOn (fun y : ℝ => c * y ^ (a - 1)) (Ioc 0 r) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul c
  have hi : Integrable (fun x : Space => f ‖x‖) := by
    rw [integrable_fun_norm_addHaar volume (f := f), integrableOn_congr_fun e1 measurableSet_Ioi]
    exact (hint.integrable_indicator measurableSet_Ioc).integrableOn
  have hv : ∫ x : Space, f ‖x‖ = 3 * (volume : Measure Space).real (ball 0 1) * (c * (r ^ a / a)) := by
    rw [integral_fun_norm_addHaar volume f, setIntegral_congr_fun measurableSet_Ioi e1, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 Ioc_subset_Ioi_self, integral_const_mul, ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl (by linarith)), hdim,
      sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    ring
  have h0 : ∀ x : Space, 0 ≤ f ‖x‖ := fun x => by
    by_cases h : ‖x‖ ≤ r
    · rw [hf, indicator_of_mem (mem_Iic.2 h)]
      exact mul_nonneg hc (Real.rpow_nonneg (norm_nonneg x) _)
    · rw [hf, indicator_of_notMem (by simpa using h)]
  rw [density, withDensity_apply _ measurableSet_closedBall, ← hv, ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0), ← lintegral_indicator measurableSet_closedBall]
  refine lintegral_congr fun x => ?_
  by_cases h : ‖x‖ ≤ r
  · rw [indicator_of_mem (by simpa using h), hf, indicator_of_mem (mem_Iic.2 h)]
  · rw [indicator_of_notMem (by simpa using h), hf, indicator_of_notMem (by simpa using h), ENNReal.ofReal_zero]

end HomogeneousMeasure

open Phi44Eps.Proofs.HomogeneousMeasure in
/-- **Homogeneous measures that are invariant under rotations** are multiples of `|x|^{a-3}dx` (A1; paper line 3892). -/
theorem homogeneousMeasure : Phi44Eps.HomogeneousMeasure.Stmt := by
  intro ρ a ha hfin hinv hhom
  set V : ℝ := (volume : Measure Space).real (ball 0 1) with hV
  have hVpos : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set c : ℝ := a * ρ.real (closedBall 0 1) / (3 * V) with hc
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg ha.le measureReal_nonneg) (by positivity)
  refine ⟨c, hc0, ?_⟩
  change ρ = density a c
  have hzero : ρ {0} = 0 := by
    have h := hhom 2 {0} two_pos (measurableSet_singleton _)
    rw [image_singleton, smul_zero] at h
    have hlt : ρ {0} ≠ ⊤ := ((measure_mono (singleton_subset_iff.2 (mem_closedBall_self zero_le_one))).trans_lt (hfin 1)).ne
    by_contra hne
    have h1 : ENNReal.ofReal ((2 : ℝ) ^ a) = 1 := by
      have h2 : 1 * ρ {0} = ENNReal.ofReal ((2 : ℝ) ^ a) * ρ {0} := by rw [one_mul]; exact h
      exact ((ENNReal.mul_left_inj hne hlt).1 h2).symm
    rw [ENNReal.ofReal_eq_one] at h1
    exact (Real.one_lt_rpow one_lt_two ha).ne' h1
  refine RotationInvariant.ext_of_closedBall hinv (map_density a c) hfin fun r => ?_
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [closedBall_eq_empty.2 hr, measure_empty, measure_empty]
  · rw [closedBall_zero, hzero]
    exact (withDensity_absolutelyContinuous _ _ (measure_singleton _)).symm
  · have e : (fun x : Space => r • x) '' closedBall 0 1 = closedBall 0 r := by
      rw [image_smul, smul_unitClosedBall, Real.norm_of_nonneg hr.le]
    rw [density_closedBall ha hc0 hr, ← e, hhom r _ hr measurableSet_closedBall, ← ofReal_measureReal (hfin 1).ne, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    congr 1
    rw [← hV, hc]
    field_simp

end Phi44Eps.Proofs
