module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrals of powers on `ℝ³`

Paper `paper/phi44eps.tex`, lines 4372–4377: the bounds `∫|x-y|⁻²|x|^{α-3} dx ≤ C|y|^{α-2}` and `∫_{|x-y| ≤ 1} |x-y|^{α-2}|x|^{α-3} dx ≤ C`, with one constant for `3/2 ≤ α ≤ 8/5`. The powers are functions with values in
`[0,∞]`, with the value `∞` at `0`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.Shifted

/-- `|x|^{-s}`, with the value `∞` at `x = 0` for `s > 0`. -/
@[expose] noncomputable def power (s : ℝ) (x : Space) : ℝ≥0∞ := ‖x‖ₑ ^ (-s)

theorem measurable_power (s : ℝ) : Measurable (power s) := by unfold power; fun_prop

theorem power_anti {s : ℝ} (hs : 0 ≤ s) {x y : Space} (h : ‖x‖ₑ ≤ ‖y‖ₑ) : power s y ≤ power s x := by
  rw [power, power, ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hs)

private theorem power_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Space) : power s x * power t x ≤ power (s + t) x := by
  by_cases h : ‖x‖ₑ = 0
  · rw [power, power, power, h, ENNReal.zero_rpow_of_neg (by linarith : -(s + t) < 0)]
    exact le_top
  · rw [power, power, power, neg_add, ENNReal.rpow_add _ _ h enorm_ne_top]

/-- The product of two powers is at most the power of the smaller argument. -/
theorem power_mul_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Space) : power s x * power t y ≤ power (s + t) x + power (s + t) y := by
  rcases le_total ‖x‖ₑ ‖y‖ₑ with h | h
  · exact ((mul_le_mul_right (power_anti ht.le h) _).trans (power_mul hs ht x)).trans le_self_add
  · exact ((mul_le_mul_left (power_anti hs.le h) _).trans (power_mul hs ht y)).trans le_add_self

private theorem radial_integrable {s : ℝ} {I : Set ℝ} (hI : MeasurableSet I) (h : IntegrableOn (fun y : ℝ => y ^ (2 - s)) (I ∩ Ioi 0)) :
    ∫⁻ x in {x : Space | ‖x‖ ∈ I}, power s x < ⊤ := by
  have h2 : Integrable (fun q : Space => I.indicator (fun y => y ^ (-s)) ‖q‖) := by
    refine (integrable_fun_norm_addHaar volume (f := I.indicator fun y => y ^ (-s))).2 ?_
    have h3 : IntegrableOn (I.indicator fun y : ℝ => y ^ (2 - s)) (Ioi 0) := by
      rwa [IntegrableOn, integrable_indicator_iff hI, IntegrableOn, Measure.restrict_restrict hI]
    refine h3.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : (0 : ℝ) < y := hy
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    by_cases hyI : y ∈ I
    · rw [indicator_of_mem hyI, indicator_of_mem hyI, ← Real.rpow_natCast y (3 - 1), ← Real.rpow_add hy0, sub_eq_add_neg]
      norm_num
    · rw [indicator_of_notMem hyI, indicator_of_notMem hyI, mul_zero]
  have hm : MeasurableSet {x : Space | ‖x‖ ∈ I} := measurable_norm hI
  refine lt_of_le_of_lt ?_ h2.2
  rw [← lintegral_indicator hm]
  refine lintegral_mono_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Space))] with x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  by_cases h' : ‖x‖ ∈ I
  · rw [indicator_of_mem (show x ∈ {x : Space | ‖x‖ ∈ I} from h'), indicator_of_mem h', power, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hx0,
      ← Real.enorm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  · rw [indicator_of_notMem (show x ∉ {x : Space | ‖x‖ ∈ I} from h')]
    exact zero_le

/-- The integral of `|x|^{-5/2}` over the unit ball. -/
@[expose] noncomputable def innerConst : ℝ≥0∞ := ∫⁻ x in {x : Space | ‖x‖ ∈ Iio (1 : ℝ)}, power (5 / 2) x

/-- The integral of `|x|^{-13/4}` over the complement of the unit ball. -/
@[expose] noncomputable def outerConst : ℝ≥0∞ := ∫⁻ x in {x : Space | ‖x‖ ∈ Ici (1 : ℝ)}, power (13 / 4) x

theorem innerConst_lt_top : innerConst < ⊤ := by
  refine radial_integrable measurableSet_Iio ?_
  have h1 : IntegrableOn (fun y : ℝ => y ^ (2 - 5 / 2 : ℝ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  exact h1.mono_set fun y hy => ⟨hy.2, le_of_lt hy.1⟩

theorem outerConst_lt_top : outerConst < ⊤ := by
  refine radial_integrable measurableSet_Ici ?_
  have h1 : IntegrableOn (fun y : ℝ => y ^ (2 - 13 / 4 : ℝ)) (Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  exact h1.mono_set inter_subset_left

private theorem power_smul (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x : Space) : power s (ρ • x) = ENNReal.ofReal (ρ ^ (-s)) * power s x := by
  rw [power, power, enorm_smul, ENNReal.mul_rpow_of_ne_top enorm_ne_top enorm_ne_top, Real.enorm_of_nonneg hρ.le, ENNReal.ofReal_rpow_of_pos hρ]

private theorem scaling (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {I : Set ℝ} (hI : MeasurableSet I) :
    ∫⁻ x in {x : Space | ‖x‖ / ρ ∈ I}, power s x = ENNReal.ofReal (ρ ^ (3 - s)) * ∫⁻ x in {x : Space | ‖x‖ ∈ I}, power s x := by
  have h1 := Measure.map_addHaar_smul (volume : Measure Space) hρ.ne'
  have hm : MeasurableSet {x : Space | ‖x‖ / ρ ∈ I} := (measurable_norm.div_const ρ) hI
  have h2 : ∫⁻ x in {x : Space | ‖x‖ / ρ ∈ I}, power s x ∂(volume : Measure Space).map (ρ • ·) = ENNReal.ofReal (ρ ^ 3)⁻¹ * ∫⁻ x in {x : Space | ‖x‖ / ρ ∈ I}, power s x := by
    rw [h1, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity)]
  have h3 : ∫⁻ x in {x : Space | ‖x‖ / ρ ∈ I}, power s x ∂(volume : Measure Space).map (ρ • ·) = ENNReal.ofReal (ρ ^ (-s)) * ∫⁻ x in {x : Space | ‖x‖ ∈ I}, power s x := by
    rw [setLIntegral_map hm (measurable_power s) (by fun_prop), ← lintegral_const_mul _ (measurable_power s)]
    have e : (ρ • · : Space → Space) ⁻¹' {x : Space | ‖x‖ / ρ ∈ I} = {x : Space | ‖x‖ ∈ I} := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hρ.le, mul_div_cancel_left₀ _ hρ.ne']
    rw [e]
    simp only [power_smul s hρ]
  have h4 : ENNReal.ofReal (ρ ^ 3) * ENNReal.ofReal (ρ ^ 3)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [h3] at h2
  rw [← one_mul (∫⁻ x in {x : Space | ‖x‖ / ρ ∈ I}, power s x), ← h4, mul_assoc, ← h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ]
  norm_num [sub_eq_add_neg]

/-- `∫_{|x| < ρ} |x|^{-s} dx ≤ K ρ^{3-s}` for `s ≤ 5/2`. -/
theorem inner_le {s : ℝ} (hs : s ≤ 5 / 2) {ρ : ℝ} (hρ : 0 < ρ) : ∫⁻ x in {x : Space | ‖x‖ < ρ}, power s x ≤ ENNReal.ofReal (ρ ^ (3 - s)) * innerConst := by
  have h := scaling s hρ (measurableSet_Iio (a := (1 : ℝ)))
  simp only [mem_Iio, div_lt_one hρ] at h
  rw [h]
  refine mul_le_mul_right (setLIntegral_mono (measurable_power _) fun x hx => ?_) _
  have h1 : ‖x‖ₑ ≤ 1 := by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
  exact ENNReal.rpow_le_rpow_of_exponent_ge h1 (by linarith)

/-- `∫_{|x| ≥ ρ} |x|^{-s} dx ≤ K ρ^{3-s}` for `s ≥ 13/4`. -/
theorem outer_le {s : ℝ} (hs : 13 / 4 ≤ s) {ρ : ℝ} (hρ : 0 < ρ) : ∫⁻ x in {x : Space | ρ ≤ ‖x‖}, power s x ≤ ENNReal.ofReal (ρ ^ (3 - s)) * outerConst := by
  have h := scaling s hρ (measurableSet_Ici (a := (1 : ℝ)))
  simp only [mem_Ici, one_le_div hρ] at h
  rw [h]
  refine mul_le_mul_right (setLIntegral_mono (measurable_power _) fun x hx => ?_) _
  have h1 : 1 ≤ ‖x‖ₑ := by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx
  exact ENNReal.rpow_le_rpow_of_exponent_le h1 (by linarith)

end Phi44Eps.Proofs.Shifted
