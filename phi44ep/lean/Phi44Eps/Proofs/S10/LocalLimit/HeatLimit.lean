module

public import Phi44Eps.Statements.S10.Calculus
import Phi44Eps.Proofs.S10.LocalLimit.Quadrature
import Phi44Eps.Proofs.S10.LocalLimit.Pointwise
import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Signed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The local limit theorem in the displacement norm

Paper, lines 3650–3654. For fixed first test position, apply the midpoint
estimate to the translated second test. Its error decays in the separation of
the centres, giving an integrable bound against the norm's weight.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace Phi44Eps.Proofs

open KernelNorm LocalLimit

private theorem unitTest_add {b : Space} {q : Space → ℝ} (hq : IsUnitTest b q) (t : Space) :
    IsUnitTest (b - t) (fun v => q (v + t)) where
  contDiff := hq.contDiff.comp (contDiff_id.add contDiff_const)
  eq_zero z hz := hq.eq_zero _ (by rw [show z + t - b = z - (b - t) by abel]; exact hz)
  bound k hk i z := by simpa only [coordDeriv, iteratedFDeriv_comp_add_right] using hq.bound k hk i (z + t)

private theorem measurableEmbedding_displacement : MeasurableEmbedding displacementConfig := by
  convert (MeasurableEquiv.finTwoArrow.symm.measurableEmbedding.comp
    (measurableEmbedding_prodMk_left (β := Space) (0 : Space))) using 1
  funext v i
  fin_cases i <;> rfl

private theorem tupleInt_displacement (q : Fin 2 → Space → ℝ) (v : Space) :
    tupleInt q (displacementConfig v) = ∫ t : Space, q 0 t * q 1 (t + v) := by
  simp only [tupleInt, displacementConfig, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, add_zero]

private theorem integral_tuple_displacement {a : Fin 2 → Space} {q : Fin 2 → Space → ℝ}
    (hq : ∀ i, IsUnitTest (a i) (q i)) (ν : Measure Space) [IsFiniteMeasure ν] :
    (∫ v, tupleInt q (displacementConfig v) ∂ν) =
      ∫ t : Space, q 0 t * ∫ v, q 1 (t + v) ∂ν := by
  have hh := isTuple_unitTest hq 0
  have hC : Continuous (fun p : Space × Space => q 0 p.2 * q 1 (p.2 + p.1)) :=
    (hh.continuous 0).comp continuous_snd |>.mul ((hh.continuous 1).comp (continuous_snd.add continuous_fst))
  have hi : Integrable (fun p : Space × Space => q 0 p.2 * q 1 (p.2 + p.1)) (ν.prod volume) := by
    refine (hh.integrable.abs.comp_snd ν).mono' hC.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (unitTest_abs_le (hq 1) _)
  simp_rw [tupleInt_displacement]
  rw [integral_integral_swap hi]
  simp_rw [integral_const_mul]

private theorem abs_configForm_heatDiff {r : ℝ} (hr : 1 ≤ r) {B : ℝ} (hB : 0 ≤ B)
    (hTest : ∀ (b : Space) (q : Space → ℝ), IsUnitTest b q →
      |(∫ v, q v ∂latticeHeatLaw r) - ∫ v, q v ∂heatLaw| ≤ B * r⁻¹ ^ 2 * decay b)
    {a : Fin 2 → Space} {q : Fin 2 → Space → ℝ} (hq : ∀ i, IsUnitTest (a i) (q i)) :
    |configForm ((signedDiff (latticeHeatLaw r) heatLaw).map displacementConfig) q| ≤
      (volume.real (closedBall (0 : Space) 1) * (B * (2 : ℝ) ^ 404)) * r⁻¹ ^ 2 * decay (a 1 - a 0) := by
  let instLatticeHeatLaw : IsProbabilityMeasure (latticeHeatLaw r) := probability_latticeHeatLaw r
  let instHeatLaw : IsProbabilityMeasure heatLaw := probability_heatLaw
  let H (ν : Measure Space) (t : Space) := q 0 t * ∫ v, q 1 (t + v) ∂ν
  have hhi (ν : Measure Space) [IsFiniteMeasure ν] : Integrable (H ν) := by
    have hh := isTuple_unitTest hq 0
    have hC : Continuous (fun p : Space × Space => q 0 p.1 * q 1 (p.1 + p.2)) :=
      (hh.continuous 0).comp continuous_fst |>.mul ((hh.continuous 1).comp (continuous_fst.add continuous_snd))
    have hi : Integrable (fun p : Space × Space => q 0 p.1 * q 1 (p.1 + p.2)) (volume.prod ν) :=
      (hh.integrable.abs.comp_fst ν).mono' hC.aestronglyMeasurable (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (unitTest_abs_le (hq 1) _))
    simpa only [H, integral_const_mul] using hi.integral_prod_left
  rw [configForm_eq, measurableEmbedding_displacement.integral_map_vectorMeasure]
  have hIntegrable (ν : Measure Space) [IsFiniteMeasure ν] :
      Integrable (fun v => tupleInt q (displacementConfig v)) ν := by
    have hU := isTuple_unitTest hq 0
    exact Integrable.of_bound (hU.continuous_tupleInt.measurable.comp
      measurable_displacementConfig).aestronglyMeasurable _
        (Eventually.of_forall fun v => hU.abs_tupleInt_le (displacementConfig v))
  rw [integral_signedDiff _ _ (hIntegrable _) (hIntegrable _),
    integral_tuple_displacement hq (latticeHeatLaw r), integral_tuple_displacement hq heatLaw]
  change |(∫ t, H (latticeHeatLaw r) t) - ∫ t, H heatLaw t| ≤ _
  rw [← integral_sub (hhi (latticeHeatLaw r)) (hhi heatLaw)]
  let d := a 1 - a 0
  let U := B * (2 : ℝ) ^ 404 * r⁻¹ ^ 2 * decay d
  let G := (closedBall (a 0) 1).indicator (fun _ => U)
  have hU : 0 ≤ U := mul_nonneg (by positivity) (decay_nonneg _)
  have hG : Integrable G := (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hpt (t : Space) : ‖H (latticeHeatLaw r) t - H heatLaw t‖ ≤ G t := by
    by_cases ht : t ∈ closedBall (a 0) 1
    · have hdec : decay (a 1 - t) ≤ (2 : ℝ) ^ 404 * decay d := by
        have hdist : ‖d‖ ≤ ‖a 1 - t‖ + 1 := by
          have hp := norm_sub_le_norm_sub_add_norm_sub (a 1) t (a 0)
          have hh := mem_closedBall_iff_norm.mp ht
          exact hp.trans (add_le_add (le_refl _) hh)
        rw [decay_eq, decay_eq, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
        have hh : (1 + ‖d‖) ^ (404 : ℕ) ≤ (2 : ℝ) ^ 404 * (1 + ‖a 1 - t‖) ^ (404 : ℕ) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by linarith only [hdist, norm_nonneg (a 1 - t)]) _
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]
        exact hh
      dsimp only [G]
      rw [indicator_of_mem ht, Real.norm_eq_abs]
      unfold H
      rw [← mul_sub, abs_mul]
      calc _ ≤ 1 * (B * r⁻¹ ^ 2 * decay (a 1 - t)) :=
            mul_le_mul (unitTest_abs_le (hq 0) t)
              (by simpa only [add_comm t] using hTest _ _ (unitTest_add (hq 1) t)) (abs_nonneg _) (by norm_num)
        _ ≤ _ := by
          rw [one_mul, show U = (B * r⁻¹ ^ 2) * ((2 : ℝ) ^ 404 * decay d) by dsimp only [U]; ac_rfl]
          exact mul_le_mul_of_nonneg_left hdec (by positivity)
    · dsimp only [G]
      rw [indicator_of_notMem ht]
      have hzero := (hq 0).eq_zero t (lt_of_not_ge (fun h => ht (mem_closedBall_iff_norm.mpr h)))
      simp only [H, hzero, zero_mul, sub_zero, norm_zero, le_refl]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hG (Eventually.of_forall hpt)).trans_eq ?_
  dsimp only [G]
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real,
    Measure.addHaar_closedBall_center volume (a 0) 1]
  dsimp only [U, d, Measure.real]
  ac_rfl

private theorem lintegral_pinned_two {F : (Fin 2 → Space) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, F a ∂pinnedVolume 2 = ∫⁻ v : Space, F (displacementConfig v) := by
  have hm : pinnedVolume 2 = Measure.pi ![(Measure.dirac 0 : Measure Space), volume] := by
    unfold pinnedVolume
    congr 1
    funext i
    fin_cases i <;> rfl
  have hp := (measurePreserving_finTwoArrow_vec (Measure.dirac (0 : Space)) volume).symm
  rw [hm, ← hp.lintegral_comp hF]
  have hM : Measurable (fun p : Space × Space => F (MeasurableEquiv.finTwoArrow.symm p)) :=
    hF.comp MeasurableEquiv.finTwoArrow.symm.measurable
  rw [lintegral_prod _ hM.aemeasurable, lintegral_dirac' _ hM.lintegral_prod_right']
  rfl

private theorem exists_displacement_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1 ≤ r →
      displacementNorm (signedDiff (latticeHeatLaw r) heatLaw) ≤ ENNReal.ofReal (B * r⁻¹ ^ 2) := by
  obtain ⟨B, hB, hTest⟩ := exists_unitTest_law_error
  let A := volume.real (closedBall (0 : Space) 1) * (B * (2 : ℝ) ^ 404)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A * tailMass.toReal, by positivity, fun r hr => ?_⟩
  let K (a : Fin 2 → Space) := ENNReal.ofReal (A * r⁻¹ ^ 2 * decay (a 1 - a 0))
  have hK (a : Fin 2 → Space) (x : Space) : K (fun i => a i + x) = K a := by
    simp only [K, show a 1 + x - (a 0 + x) = a 1 - a 0 by abel]
  let μ := (signedDiff (latticeHeatLaw r) heatLaw).map displacementConfig
  have hsup : ∀ a, testSup μ a ≤ K a := testSup_le hK fun a q hq => by
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (abs_configForm_heatDiff hr hB (hTest r hr) hq)
  have hKM : Measurable K :=
    (measurable_const.mul (measurable_decay.comp (by fun_prop))).ennreal_ofReal
  rw [displacementNorm, configNorm_eq]
  refine (lintegral_mono fun a => mul_le_mul_right (hsup a) (weight a)).trans_eq ?_
  have hwK : Measurable (fun a => weight a * K a) := measurable_weight.mul hKM
  rw [lintegral_pinned_two hwK]
  have he (v : Space) : weight (displacementConfig v) * K (displacementConfig v) =
      ENNReal.ofReal (A * r⁻¹ ^ 2) * tail v := by
    have hd : configDiam (displacementConfig v) = ‖v‖ := by
      simp [configDiam, displacementConfig, Matrix.range_cons, Metric.diam_pair, Set.pair_comm]
    have hv : displacementConfig v 1 - displacementConfig v 0 = v := by
      simp [displacementConfig]
    dsimp only [K]
    rw [weight_eq, hd, hv, ENNReal.ofReal_mul (by positivity : 0 ≤ A * r⁻¹ ^ 2), tail_eq]
    ac_rfl
  simp_rw [he]
  rw [lintegral_const_mul _ measurable_tail, ← tailMass]
  calc ENNReal.ofReal (A * r⁻¹ ^ 2) * tailMass =
      ENNReal.ofReal (A * r⁻¹ ^ 2) * ENNReal.ofReal tailMass.toReal :=
        congrArg _ (ENNReal.ofReal_toReal tailMass_ne_top).symm
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ A * r⁻¹ ^ 2)]
      ac_rfl

/-- The exponential local limit and the weighted displacement estimate (paper, line 3652). -/
public theorem latticeHeatKernelLimit : LatticeHeatKernelLimit.Stmt := by
  obtain ⟨C, hC, hpoint⟩ := exists_scaled_pointwise
  obtain ⟨B, hB, hnorm⟩ := exists_displacement_bound
  refine ⟨1, one_pos, C + B, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hp : r ^ (-2 : ℝ) = r⁻¹ ^ 2 := by rw [Real.rpow_neg hr0.le, Real.rpow_two, inv_pow]
  rw [hp]
  refine ⟨fun x => (hpoint r hr x).trans ?_, probability_latticeHeatLaw r, probability_heatLaw,
    (hnorm r hr).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (sq_nonneg _)))⟩
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hB) (sq_nonneg _)) (Real.exp_pos _).le

end Phi44Eps.Proofs
