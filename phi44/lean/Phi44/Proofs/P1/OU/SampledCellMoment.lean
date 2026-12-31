module

public import Phi44.Proofs.P1.OU.SampledCellDifference
public import Phi44.Proofs.P1.OU.CriticalMarginalMoments
import Phi44.Proofs.P1.OU.CellTestIntegrability

/-!
# Comparing cell averages and samples in the critical law

The physical-space estimate of the cell discrepancy yields a second
moment of order R⁻². Absolute convergence identifies the comparison
with the actual point-sampled lattice observable.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Phi44.Proofs

/-- At every stationary marginal the mean discrepancy between a cell
test and its sampled lattice test is bounded uniformly by the mesh size. -/
public theorem ou_sampled_cell_error_le (hCrit : CriticalPoint.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ (f : SchwartzTestFn), ∃ C ≥ (0 : ℝ), ∀ g ∈ Ioo 0 g₀,
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Field},
      HasLaw X (criticalLaw g) P → ∀ R ≥ (1 : ℝ),
        let A := fun w => ∫ y, f y * (R * X w (floorSite R y))
        let S := fun w => ∑' x : Site, ouSampleWeight f R x * X w x
        Integrable (fun w => A w - S w) P ∧ (∫ w, |A w - S w| ∂P) ≤ C / R := by
  obtain ⟨d, hd, B, hB, hVar⟩ := ou_general_cell_second_moment hCrit
  obtain ⟨e, he, hMom⟩ := ou_critical_spin_second_moment hCrit
  refine ⟨min d e, lt_min hd he, fun f => ?_⟩
  obtain ⟨c, hc, hEnv⟩ := ou_cell_sampling_envelope f
  let W := fun y : Space => (1 + ‖y‖)⁻¹ ^ 6
  have hW : Integrable W := ou_cell_sampling_kernel_integrable
  let M := ∫ y, W y
  have hM : 0 ≤ M := integral_nonneg fun _ => by dsimp [W]; positivity
  let C := B * (ouTestGreenUnit + M) * (c ^ 2 * M)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB.le (add_nonneg ou_testGreenUnit_nonneg hM))
    (mul_nonneg (sq_nonneg _) hM)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun g hg Ω _ P _ X hX R hR => ?_⟩
  intro A S
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let F := fun y : Space => f y - f (ouCellCorner R y)
  have hFm : Measurable F := f.continuous.measurable.sub (f.continuous.measurable.comp (ou_cell_corner_measurable R))
  have hDom : Integrable (fun y => (c / R) * W y) := hW.const_mul _
  have hF : Integrable F := hDom.mono' hFm.aestronglyMeasurable
    (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hEnv R hR y)
  have hAbs : (∫ y, |F y|) ≤ c / R * M := by
    refine (integral_mono hF.abs hDom (hEnv R hR)).trans_eq ?_
    rw [integral_const_mul]
  have hSup (y : Space) : |F y| ≤ c / R := by
    have hW₀ : W y ≤ 1 := by
      change (1 + ‖y‖)⁻¹ ^ 6 ≤ 1
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [norm_nonneg y]))
    exact (hEnv R hR y).trans (mul_le_of_le_one_right (div_nonneg hc hR₀.le) hW₀)
  have hXMom (x : Site) : (∫⁻ w, ‖X w x‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal (latticeGreen 0) := by
    rw [hX.lintegral_comp (f := fun z => ‖z x‖ₑ ^ 2) ((measurable_pi_apply x).enorm.pow_const 2).aemeasurable]
    exact hMom g ⟨hg.1, hg.2.trans_le (min_le_right _ _)⟩ x
  have hMoment (x : Site) := ou_first_moment_of_second
    ((measurable_pi_apply x).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable ENNReal.ofReal_lt_top (hXMom x)
  have hFI := ou_cell_test_integrable_ae hX.aemeasurable R F hF hMoment
  have hfI := ou_cell_test_integrable_ae hX.aemeasurable R f f.integrable hMoment
  have hCorner : Integrable (fun y => f (ouCellCorner R y)) :=
    (f.integrable.sub hF).congr (Eventually.of_forall fun y => sub_sub_cancel _ _)
  have hCornerI := ou_cell_test_integrable_ae hX.aemeasurable R _ hCorner hMoment
  have hEq : (fun w => A w - S w) =ᵐ[P] fun w => ∫ y, F y * (R * X w (floorSite R y)) := by
    filter_upwards [hfI, hCornerI] with w hw hfC
    have hh := ou_hasSum_general_cells hfC
    simp_rw [ou_cell_function_corner_eq f hR₀] at hh
    change (∫ y, f y * (R * X w (floorSite R y))) - S w =
      ∫ y, F y * (R * X w (floorSite R y))
    rw [show S w = _ from hh.tsum_eq]
    simp only [F, sub_mul]
    exact (integral_sub hw hfC).symm
  have hVar' := hVar g ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩ hX hR₀ F hF _ (div_nonneg hc hR₀.le)
    (Eventually.of_forall hSup) 1 zero_lt_one hFI
  have hV : (∫⁻ w, ‖A w - S w‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal (C / R ^ 2) := by
    rw [lintegral_congr_ae (hEq.mono fun _ hw => congrArg (fun z : ℝ => ‖z‖ₑ ^ 2) hw)]
    exact hVar'.trans (ENNReal.ofReal_le_ofReal (by
      simp only [one_pow, one_mul, inv_one]
      calc
        _ ≤ (B * (c / R * ouTestGreenUnit + c / R * M)) * (c / R * M) := by
          refine mul_le_mul ?_ hAbs (integral_nonneg fun _ => abs_nonneg _) ?_
          · exact mul_le_mul_of_nonneg_left (add_le_add_right hAbs _) hB.le
          · exact mul_nonneg hB.le (add_nonneg (mul_nonneg (div_nonneg hc hR₀.le) ou_testGreenUnit_nonneg)
              (mul_nonneg (div_nonneg hc hR₀.le) hM))
        _ = _ := by dsimp [C]; ring))
  have hA : AEStronglyMeasurable A P := by
    have ha : A =ᵐ[P] fun w => ∑' x : Site, ouCellCoef f R x * X w x := by
      filter_upwards [hfI] with w hw
      exact (ou_hasSum_cells hw).tsum_eq.symm
    exact (AEStronglyMeasurable.tsum fun x => ((measurable_pi_apply x).comp_aemeasurable
      hX.aemeasurable).aestronglyMeasurable.const_mul (ouCellCoef f R x)).congr ha.symm
  have hS : AEStronglyMeasurable S P :=
    AEStronglyMeasurable.tsum fun x => ((measurable_pi_apply x).comp_aemeasurable
      hX.aemeasurable).aestronglyMeasurable.const_mul _
  obtain ⟨hi, hle⟩ := ou_first_moment_of_second (hA.sub hS) ENNReal.ofReal_lt_top hV
  refine ⟨hi, hle.trans_eq ?_⟩
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_div hC,
    Real.sqrt_sq hR₀.le]

end Phi44.Proofs
