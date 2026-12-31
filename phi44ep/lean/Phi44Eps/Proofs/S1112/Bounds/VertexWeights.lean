module

public import Phi44Eps.Proofs.S1112.Bounds.VertexAlgebra
import Phi44Eps.Proofs.S10.Calculus.Transport
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted moments of traces and stars

Paper lines 4468–4471. These estimates use the nonnegative majorants of the
signed forcing and retain the small mass factor on a traced leg.
-/

open MeasureTheory Set Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Bounds

/-- The spatial second moment with the mass included. -/
@[expose] public noncomputable def spatialMoment (x : Space) : ℝ≥0∞ := ENNReal.ofReal (1 + ‖x‖ ^ 2)

/-- The inverse-square weight, including its value at the origin. -/
@[expose] public noncomputable def inverseSquare (x : Space) : ℝ≥0∞ := (‖x‖ₑ ^ 2)⁻¹

/-- Combined weight of a configuration in (e.ampl.Sbound). -/
@[expose] public noncomputable def vertexWeight {m : ℕ} [NeZero m] (z : Fin m → Space) : ℝ≥0∞ :=
    ENNReal.ofReal (1 + configDiam z ^ 2) + inverseSquare (z 0 - z 1)

public theorem spatialMoment_measurable : Measurable spatialMoment := by unfold spatialMoment; fun_prop
public theorem inverseSquare_measurable : Measurable inverseSquare := by unfold inverseSquare; fun_prop
public theorem vertexWeight_measurable {m : ℕ} [NeZero m] : Measurable (vertexWeight : (Fin m → Space) → ℝ≥0∞) := by
  unfold vertexWeight
  exact (((continuous_const.add (KernelNorm.continuous_configDiam.pow 2)).measurable).ennreal_ofReal).add (inverseSquare_measurable.comp (by fun_prop))

public theorem mass_le_spatialMoment (μ : Measure Space) : μ univ ≤ ∫⁻ x, spatialMoment x ∂μ := by
  rw [← lintegral_one]
  exact lintegral_mono fun x => by rw [← ENNReal.ofReal_one, spatialMoment]; exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg ‖x‖])

private theorem star_diam_le (z : Fin 4 → Space) : configDiam (pinConfig z) ^ 2 ≤ 4 * ∑ i, ‖z i‖ ^ 2 := by
  obtain ⟨i, j, h⟩ := Derivatives.exists_configDiam_le (pinConfig z)
  have h1 : ‖pinConfig z i - pinConfig z j‖ = ‖z i - z j‖ := by simp [pinConfig]
  have h2 := norm_sub_le (z i) (z j)
  have hi : ‖z i‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 := single_le_sum (fun j _ => sq_nonneg ‖z j‖) (mem_univ i)
  have hj : ‖z j‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 := single_le_sum (fun j _ => sq_nonneg ‖z j‖) (mem_univ j)
  have hd : 0 ≤ configDiam (pinConfig z) := Metric.diam_nonneg
  rw [h1] at h
  have hw : configDiam (pinConfig z) ≤ ‖z i‖ + ‖z j‖ := h.trans h2
  nlinarith [sq_nonneg (‖z i‖ - ‖z j‖), mul_nonneg hd (sub_nonneg.mpr hw), mul_nonneg (norm_nonneg (z i)) (sub_nonneg.mpr hw), mul_nonneg (norm_nonneg (z j)) (sub_nonneg.mpr hw)]

public theorem star_polynomial_bound (ν : Fin 4 → Measure Space) [∀ i, IsFiniteMeasure (ν i)]
    (M : Fin 4 → ℝ≥0∞) (hM : ∀ i, ∫⁻ x, spatialMoment x ∂ν i ≤ M i) :
    ∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂starConfig ν ≤ 16 * ∏ i, M i := by
  have hw : Measurable (fun z : Fin 4 → Space => ENNReal.ofReal (1 + configDiam z ^ 2)) :=
    ((continuous_const.add (KernelNorm.continuous_configDiam.pow 2)).measurable).ennreal_ofReal
  rw [starConfig, lintegral_map hw (by unfold pinConfig; fun_prop)]
  have hb (z : Fin 4 → Space) : ENNReal.ofReal (1 + configDiam (pinConfig z) ^ 2) ≤ 4 * ∑ i, spatialMoment (z i) := by
    have h₁ := star_diam_le z
    unfold spatialMoment
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ 1 + ‖z i‖ ^ 2 by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact ENNReal.ofReal_le_ofReal (by simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; linarith)
  refine (lintegral_mono hb).trans ?_
  have hsm : Measurable (fun z : Fin 4 → Space => ∑ i, spatialMoment (z i)) := Finset.measurable_sum _ (fun i _ => spatialMoment_measurable.comp (measurable_pi_apply i))
  have hme (i : Fin 4) : Measurable (fun z : Fin 4 → Space => spatialMoment (z i)) := spatialMoment_measurable.comp (measurable_pi_apply i)
  rw [lintegral_const_mul _ hsm, lintegral_finsetSum _ (fun i _ => hme i)]
  have hl (i : Fin 4) : (∫⁻ z : Fin 4 → Space, spatialMoment (z i) ∂Measure.pi ν) ≤ ∏ i, M i := by
    have he : (∫⁻ z : Fin 4 → Space, spatialMoment (z i) ∂Measure.pi ν) =
        (∏ j ∈ univ.erase i, ν j univ) * ∫⁻ x, spatialMoment x ∂ν i := by
      rw [← lintegral_map spatialMoment_measurable (measurable_pi_apply i), Measure.pi_map_eval, lintegral_smul_measure, smul_eq_mul]
    rw [he, ← prod_erase_mul univ M (mem_univ i)]
    exact mul_le_mul' (Finset.prod_le_prod fun j _ => (mass_le_spatialMoment _).trans (hM j)) (hM i)
  refine (mul_le_mul' (le_refl (4 : ℝ≥0∞)) (sum_le_sum fun i _ => hl i)).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc]
  norm_num

private theorem pi_four (ν : Fin 4 → Measure Space) [∀ i, IsFiniteMeasure (ν i)] :
    Measure.pi ν = (((ν 0).prod (ν 1)).prod ((ν 2).prod (ν 3))).map fun p => ![p.1.1, p.1.2, p.2.1, p.2.2] := by
  have hm : Measurable fun p : (Space × Space) × (Space × Space) => ![p.1.1, p.1.2, p.2.1, p.2.2] := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h : (fun p : (Space × Space) × (Space × Space) => ![p.1.1, p.1.2, p.2.1, p.2.2]) ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) := by
    ext p
    simp [Set.mem_pi, Fin.forall_fin_succ, and_assoc]
  rw [h, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four, mul_assoc, mul_assoc, mul_assoc]

public theorem star_inverse_eq (ν : Fin 4 → Measure Space) [∀ i, IsFiniteMeasure (ν i)] :
    (∫⁻ z, inverseSquare (z 0 - z 1) ∂starConfig ν) =
      (∫⁻ p, inverseSquare (p.1 - p.2) ∂(ν 0).prod (ν 1)) * (ν 2) univ * (ν 3) univ := by
  have hf : Measurable (fun z : Fin 4 → Space => inverseSquare (z 0 - z 1)) := inverseSquare_measurable.comp (by fun_prop)
  rw [starConfig, lintegral_map hf (by unfold pinConfig; fun_prop)]
  have he (z : Fin 4 → Space) : pinConfig z 0 - pinConfig z 1 = z 0 - z 1 := by simp [pinConfig]
  simp_rw [he]
  have hm : Measurable fun p : (Space × Space) × (Space × Space) => ![p.1.1, p.1.2, p.2.1, p.2.2] := by
    refine Measurable.of_eval fun i => ?_; fin_cases i <;> simp <;> fun_prop
  rw [pi_four ν, lintegral_map hf hm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp : Measurable (fun p : (Space × Space) × (Space × Space) => inverseSquare (p.1.1 - p.1.2)) := inverseSquare_measurable.comp (by fun_prop)
  rw [lintegral_prod _ hp.aemeasurable]
  simp only [lintegral_const, mul_assoc]
  have hf' : Measurable (fun p : Space × Space => inverseSquare (p.1 - p.2)) := inverseSquare_measurable.comp (by fun_prop)
  rw [lintegral_mul_const _ hf']
  have hmass : ((ν 2).prod (ν 3)) univ = (ν 2) univ * (ν 3) univ := by rw [← Set.univ_prod_univ, Measure.prod_prod]
  rw [hmass]

public theorem trace_vertex_weight_bound {k : Space → ℝ} {M : ℝ} (hk : Measurable k) (hM : ∀ x, k x ≤ M)
    (μ : Measure (Fin 6 → Space)) :
    ∫⁻ z, vertexWeight z ∂configTrace k (m := 4) μ ≤ ENNReal.ofReal M * ∫⁻ z, vertexWeight z ∂μ := by
  refine (lintegral_mono' (configTrace_bound k hk hM μ) le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map vertexWeight_measurable (by fun_prop)]
  refine mul_le_mul' le_rfl (lintegral_mono fun z => ?_)
  have hd : configDiam (fun i : Fin 4 => z (Fin.castAdd 2 i)) ≤ configDiam z :=
    Metric.diam_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd 2 i, rfl⟩) (Set.finite_range z).isBounded
  unfold vertexWeight
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact add_le_add_right (pow_le_pow_left₀ (show 0 ≤ configDiam (fun i : Fin 4 => z (Fin.castAdd 2 i)) from Metric.diam_nonneg) hd 2) 1

public theorem pairTrace_weight_bound {ε r : ℝ} {M : ℝ} (hM : ∀ x, cutDensity ε r x ≤ M) (μ : Measure (Fin 4 → Space)) :
    ∫⁻ x, (spatialMoment x + inverseSquare x) ∂pairTrace ε r μ ≤ ENNReal.ofReal M * ∫⁻ z, vertexWeight z ∂μ := by
  have hk : Measurable (cutDensity ε r) := by unfold cutDensity spaceHeatKernel; fun_prop
  have hf : Measurable (fun x => spatialMoment x + inverseSquare x) := spatialMoment_measurable.add inverseSquare_measurable
  rw [pairTrace, lintegral_map hf (by fun_prop)]
  refine (lintegral_mono' (configTrace_bound _ hk hM μ) le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  have hmeas : Measurable (fun z : Fin 2 → Space => spatialMoment (z 0 - z 1) + inverseSquare (z 0 - z 1)) := hf.comp (by fun_prop)
  rw [lintegral_map hmeas (by fun_prop)]
  refine mul_le_mul' le_rfl (lintegral_mono fun z => ?_)
  have hd : ‖z 0 - z 1‖ ≤ configDiam z := Derivatives.norm_sub_le_configDiam z 0 1
  unfold vertexWeight spatialMoment
  change ENNReal.ofReal (1 + ‖z 0 - z 1‖ ^ 2) + inverseSquare (z 0 - z 1) ≤ _
  exact add_le_add (ENNReal.ofReal_le_ofReal (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hd 2) 1)) le_rfl

end Phi44Eps.Proofs.Bounds
