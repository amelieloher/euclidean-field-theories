module

public import Phi44Eps.Proofs.S1112.Bounds.JumpWeights
public import Phi44Eps.Proofs.S1112.Free.Heat
import Phi44Eps.Proofs.S1112.Free.Symbol
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Finite uniform moments of the jump law

Paper line 4486. A Gaussian convolution has a bounded density, so the
inverse-square moment of each translate is uniformly bounded in dimension
three. Its second moment is controlled by the unit Gaussian and the
second moment of the cutoff covariance.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.Bounds

public theorem inverseSquare_ball_finite : (∫⁻ x in Metric.ball (0 : Space) 1, inverseSquare x) ≠ ∞ := by
  let f : Space → ℝ := fun x => ‖x‖ ^ (-2 : ℝ)
  have hf : IntegrableOn f (Metric.ball 0 1) volume := by
    apply integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Space)) (C := 1) (α := 2) (by simp) (by norm_num)
    · exact .of_forall fun x => by dsimp [f]; rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
    · dsimp [f]
      simp_rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
      exact ((continuous_norm.pow 2).measurable.inv).aestronglyMeasurable
  have ha : ∀ᵐ x ∂(volume : Measure Space), x ≠ 0 := by rw [ae_iff]; simp
  have h : ∫⁻ x in Metric.ball (0 : Space) 1, inverseSquare x = ∫⁻ x in Metric.ball (0 : Space) 1, ENNReal.ofReal (f x) := by
    refine lintegral_congr_ae ((ae_restrict_of_ae ha).mono fun x hx => ?_)
    change (‖x‖ₑ ^ 2)⁻¹ = ENNReal.ofReal (‖x‖ ^ (-2 : ℝ))
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.rpow_neg (norm_nonneg _), Real.rpow_two, ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [h, ← ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_ne_top

public theorem inverseSquare_translate_bound (N : Measure Space) {K : ℝ≥0∞}
    (hN : N ≤ K • volume) (v : Space) : ∫⁻ x, inverseSquare (v + x) ∂N ≤
      K * (∫⁻ x in Metric.ball (0 : Space) 1, inverseSquare x) + N univ := by
  let M := N.map (fun x => v + x)
  have hv : Measurable (fun x : Space => v + x) := by fun_prop
  have hM : M ≤ K • volume := by
    have h := Measure.map_mono hN hv
    rw [Measure.map_smul _ hv.aemeasurable, (measurePreserving_add_left volume v).map_eq] at h
    exact h
  rw [← lintegral_map inverseSquare_measurable hv, ← lintegral_add_compl _ measurableSet_ball]
  change (∫⁻ x in Metric.ball (0 : Space) 1, inverseSquare x ∂M) + (∫⁻ x in (Metric.ball (0 : Space) 1)ᶜ, inverseSquare x ∂M) ≤ _
  refine add_le_add ?_ ?_
  · refine (lintegral_mono' (Measure.restrict_mono le_rfl hM) le_rfl).trans_eq ?_
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  · have hh : ∀ᵐ x ∂M.restrict (Metric.ball (0 : Space) 1)ᶜ, inverseSquare x ≤ 1 := by
      refine (ae_restrict_iff' measurableSet_ball.compl).mpr (.of_forall fun x hx => ?_)
      have hn : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
      have he : 1 ≤ ‖x‖ₑ := by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hn
      unfold inverseSquare
      exact ENNReal.inv_le_one.mpr (one_le_pow₀ he)
    refine (lintegral_mono_ae hh).trans ?_
    rw [lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (subset_univ _)).trans_eq (Measure.map_apply hv MeasurableSet.univ |> fun h => by rw [h, preimage_univ])

public theorem convolution_density_majorant (P Q : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {K : ℝ≥0∞} (hQ : Q ≤ K • volume) : Q.conv P ≤ (K * P univ) • volume := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [← lintegral_indicator_one hA, Measure.conv_comm Q P]
  have hm : Measurable (A.indicator (fun _ : Space => (1 : ℝ≥0∞))) := measurable_const.indicator hA
  change (∫⁻ y, A.indicator (fun _ : Space => (1 : ℝ≥0∞)) y ∂P.conv Q) ≤ _
  rw [Measure.lintegral_conv hm]
  have he (x : Space) : ∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) (x + y) ∂Q ≤ K * volume A := by
    refine (lintegral_mono' hQ le_rfl).trans_eq ?_
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_add_left_eq_self (A.indicator fun _ => (1 : ℝ≥0∞)), lintegral_indicator hA, setLIntegral_const, one_mul]
  refine (lintegral_mono he).trans_eq ?_
  rw [lintegral_const, Measure.smul_apply, smul_eq_mul]
  ring

private theorem heat_square_finite : (∫⁻ x, squareWeight x ∂(volume.withDensity fun x => ENNReal.ofReal (FreeField.heat 1 x))) ≠ ∞ := by
  have hm : Measurable (fun x : Space => ENNReal.ofReal (FreeField.heat 1 x)) := (FreeField.continuous_heat 1).measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hm squareWeight_measurable]
  have hf : Integrable (fun x : Space => FreeField.heat 1 x * ‖x‖ ^ 2) := by
    refine ((FreeField.integrable_gauss (b := 1 / 8) (by norm_num)).const_mul (8 * (4 * Real.pi) ^ (-(3 / 2 : ℝ)))).mono' (((FreeField.continuous_heat 1).mul (continuous_norm.pow 2)).aestronglyMeasurable) (.of_forall fun x => ?_)
    have h : ‖x‖ ^ 2 ≤ 8 * Real.exp (‖x‖ ^ 2 / 8) := by nlinarith [Real.add_one_le_exp (‖x‖ ^ 2 / 8)]
    rw [Real.norm_of_nonneg (mul_nonneg (FreeField.heat_nonneg zero_le_one x) (sq_nonneg _)), FreeField.heat]
    norm_num only [mul_one]
    calc _ ≤ (4 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖x‖ ^ 2 / 4)) * (8 * Real.exp (‖x‖ ^ 2 / 8)) := by gcongr
         _ = _ := by
           rw [show (4 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖x‖ ^ 2 / 4)) * (8 * Real.exp (‖x‖ ^ 2 / 8)) = (8 * (4 * Real.pi) ^ (-(3 / 2 : ℝ))) * (Real.exp (-(‖x‖ ^ 2 / 4)) * Real.exp (‖x‖ ^ 2 / 8)) by ring, ← Real.exp_add]
           congr 2
           ring
  have he (x : Space) : ENNReal.ofReal (FreeField.heat 1 x) * squareWeight x = ENNReal.ofReal (FreeField.heat 1 x * ‖x‖ ^ 2) := by
    rw [squareWeight, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (FreeField.heat_nonneg zero_le_one _)]
  change (∫⁻ x, ENNReal.ofReal (FreeField.heat 1 x) * squareWeight x) ≠ ∞
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun x => mul_nonneg (FreeField.heat_nonneg zero_le_one x) (sq_nonneg _))]
  exact ENNReal.ofReal_ne_top

public theorem jump_second_moment_bound (P Q : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure Q] (hQ : IsEvenMeasure Q) :
    ∫⁻ x, squareWeight x ∂Q.conv P = Q univ * (∫⁻ x, squareWeight x ∂P) + (∫⁻ x, squareWeight x ∂Q) * P univ := by
  rw [Measure.conv_comm Q P, Measure.lintegral_conv squareWeight_measurable]
  simp_rw [even_square_shift Q hQ]
  have hm : Measurable (fun x => Q univ * squareWeight x) := measurable_const.mul squareWeight_measurable
  rw [lintegral_add_left hm, lintegral_const_mul _ squareWeight_measurable, lintegral_const]

public theorem unit_jump_bounds {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1)
    (P : Measure Space) [IsFiniteMeasure P] (_hP : IsEvenMeasure P) {M D : ℝ≥0∞}
    (hM : ∫⁻ x, spatialMoment x ∂P ≤ M) (hD : ENNReal.ofReal (alphaExp ε * cutMass ε 1) ≤ D) :
    let N := (cutDensityMeasure ε 1).conv P
    N univ = ENNReal.ofReal (alphaExp ε * cutMass ε 1) * P univ ∧
    (∫⁻ x, squareWeight x ∂N) ≤ D * M + D * (∫⁻ x, squareWeight x ∂(volume.withDensity fun x => ENNReal.ofReal (FreeField.heat 1 x))) * M ∧
    ∀ v : Space, ∫⁻ x, inverseSquare (v + x) ∂N ≤ D * ENNReal.ofReal ((4 * Real.pi) ^ (-(3 / 2 : ℝ))) * M * (∫⁻ x in Metric.ball (0 : Space) 1, inverseSquare x) + D * M := by
  let Q := cutDensityMeasure ε 1
  let N := Q.conv P
  let H := volume.withDensity fun x => ENNReal.ofReal (FreeField.heat 1 x)
  have hQmass : Q univ = ENNReal.ofReal (alphaExp ε * cutMass ε 1) := jump_cutDensity_mass he he' one_pos
  have hQfin : IsFiniteMeasure Q := ⟨by rw [hQmass]; exact ENNReal.ofReal_lt_top⟩
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  have hc : 0 ≤ alphaExp ε * cutMass ε 1 := mul_nonneg hα (FreeField.cutMass_pos he' one_pos).le
  have hscale : Q = ENNReal.ofReal (alphaExp ε * cutMass ε 1) • H := by
    unfold Q cutDensityMeasure H
    simp only [cutDensity, show spaceHeatKernel 1 = FreeField.heat 1 from by funext x; simp [spaceHeatKernel, FreeField.heat], ENNReal.ofReal_mul hc]
    exact withDensity_smul _ ((FreeField.continuous_heat 1).measurable.ennreal_ofReal)
  have hmass : N univ = Q univ * P univ := by unfold N Measure.conv; rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod]
  have hp0 : P univ ≤ M := (mass_le_spatialMoment P).trans hM
  have hp2 : ∫⁻ x, squareWeight x ∂P ≤ M := (lintegral_mono fun x => by rw [squareWeight, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]; exact ENNReal.ofReal_le_ofReal (by linarith)).trans hM
  change N univ = ENNReal.ofReal (alphaExp ε * cutMass ε 1) * P univ ∧ _
  refine ⟨hmass.trans (by rw [hQmass]), ?_, ?_⟩
  · change (∫⁻ x, squareWeight x ∂Q.conv P) ≤ D * M + D * (∫⁻ x, squareWeight x ∂H) * M
    rw [jump_second_moment_bound P Q (jump_cutDensity_even ε 1), hQmass, hscale, lintegral_smul_measure, smul_eq_mul]
    exact add_le_add (mul_le_mul' hD hp2) (mul_le_mul' (mul_le_mul' hD le_rfl) hp0)
  · intro v
    have hQdom : Q ≤ (D * ENNReal.ofReal ((4 * Real.pi) ^ (-(3 / 2 : ℝ)))) • volume := by
      rw [hscale]
      refine Measure.le_iff'.2 fun A => ?_
      rw [Measure.smul_apply, smul_eq_mul, Measure.smul_apply, smul_eq_mul, mul_assoc]
      refine mul_le_mul' hD ?_
      have hdom : H ≤ ENNReal.ofReal ((4 * Real.pi) ^ (-(3 / 2 : ℝ))) • volume := by
        unfold H
        rw [← withDensity_const]
        apply withDensity_mono
        refine .of_forall fun x => ?_
        apply ENNReal.ofReal_le_ofReal
        unfold FreeField.heat
        rw [mul_one]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      exact hdom A
    have hNdom : N ≤ (D * ENNReal.ofReal ((4 * Real.pi) ^ (-(3 / 2 : ℝ))) * M) • volume := (convolution_density_majorant P Q hQdom).trans (Measure.le_iff'.2 fun A => by simp only [Measure.smul_apply, smul_eq_mul]; exact mul_le_mul' (mul_le_mul' le_rfl hp0) le_rfl)
    exact (inverseSquare_translate_bound N hNdom v).trans (add_le_add le_rfl (hmass.trans_le (mul_le_mul' (hQmass.trans_le hD) hp0)))

public theorem heat_square_ne_top : (∫⁻ x, squareWeight x ∂(volume.withDensity fun x => ENNReal.ofReal (FreeField.heat 1 x))) ≠ ∞ := heat_square_finite

end Phi44Eps.Proofs.Bounds
