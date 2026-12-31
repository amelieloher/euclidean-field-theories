module

public import Phi44Eps.Statements.S19.ConstantStatements
import Phi44Eps.Proofs.S19.Constant.Radial
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lemma 19.2, the first bound (e.upper.single)

Paper `paper/phi44eps.tex`, lines 8034–8038 and 8055. The target is `upperConstantSingle`. With `s = |q₁|/2` the space is divided into `|q₂| ≤ s`, `|q₁+q₂| ≤ s` and the rest, where
`|q₂| ≤ 3|q₁+q₂|`. The first two parts give `C|q₁|^{3-2α}`; the last one is at most the radial integral `9 ∫_{|q| > s} e^{-|q|^α} |q|^{-2α} dq`, in which `t^{3-2α} ≤ s^{3-2α}`, so that
`∫_s^∞ e^{-t^α} dt/t` is left, at most `log₊(1/s) + 1`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace GammaConstant

private noncomputable def tailProfile (s α t : ℝ) : ℝ≥0∞ := (Ioi s).indicator (fun t => .ofReal (9 * (Real.exp (-t ^ α) * t ^ (-(2 * α))))) t

private theorem measurable_tailProfile (s α : ℝ) : Measurable (tailProfile s α) :=
  (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (9 * (Real.exp (-t ^ α) * t ^ (-(2 * α))))).indicator measurableSet_Ioi

private theorem lintegral_inv_le {s : ℝ} (hs : 0 < s) : ∫⁻ t in Ioc s 1, .ofReal t⁻¹ ≤ .ofReal (Real.posLog (1 / s)) := by
  rcases le_or_gt 1 s with h | h
  · rw [Ioc_eq_empty (not_lt.2 h), Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
  · have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc s 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le h.le]
      exact intervalIntegral.intervalIntegrable_inv (fun t ht => by rw [uIcc_of_le h.le] at ht; exact (hs.trans_le ht.1).ne') continuousOn_id
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => inv_nonneg.2 (hs.trans ht.1).le),
      ← intervalIntegral.integral_of_le h.le, integral_inv_of_pos hs one_pos]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

private theorem lintegral_exp : ∫⁻ t in Ioi (0 : ℝ), .ofReal (Real.exp (-t)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0) (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero,
    ENNReal.ofReal_one]

private theorem tail_pointwise {s α t : ℝ} (hs : 0 < s) (hα : 3 / 2 ≤ α) (ht : s < t) :
    t ^ 2 * (9 * (Real.exp (-t ^ α) * t ^ (-(2 * α)))) ≤ 9 * s ^ (3 - 2 * α) * (t⁻¹ * Real.exp (-t ^ α)) := by
  have ht0 := hs.trans ht
  have h1 : t ^ 2 * t ^ (-(2 * α)) = t ^ (3 - 2 * α) * t⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; push_cast; ring
  have h2 : t ^ (3 - 2 * α) ≤ s ^ (3 - 2 * α) := Real.rpow_le_rpow_of_nonpos hs ht.le (by linarith)
  calc _ = 9 * (t ^ 2 * t ^ (-(2 * α))) * Real.exp (-t ^ α) := by ring
    _ = 9 * t ^ (3 - 2 * α) * (t⁻¹ * Real.exp (-t ^ α)) := by rw [h1]; ring
    _ ≤ _ := by gcongr

private theorem lintegral_tailProfile_le {s α : ℝ} (hs : 0 < s) (hα : 3 / 2 ≤ α) :
    ∫⁻ q : Space, tailProfile s α ‖q‖ ≤ .ofReal (4 * Real.pi * (9 * s ^ (3 - 2 * α) * (Real.posLog (1 / s) + 1))) := by
  rw [lintegral_radial (measurable_tailProfile s α), ENNReal.ofReal_mul (p := 4 * Real.pi) (by positivity)]
  refine mul_le_mul_right ?_ _
  have hm : Measurable fun t : ℝ => (Ioc s 1).indicator (fun t => ENNReal.ofReal t⁻¹) t := (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal t⁻¹).indicator measurableSet_Ioc
  calc ∫⁻ t in Ioi (0 : ℝ), .ofReal (t ^ 2) * tailProfile s α t
      ≤ ∫⁻ t in Ioi (0 : ℝ), .ofReal (9 * s ^ (3 - 2 * α)) * ((Ioc s 1).indicator (fun t => .ofReal t⁻¹) t + .ofReal (Real.exp (-t))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        by_cases h : t ∈ Ioi s
        · rw [tailProfile, indicator_of_mem h, ← ENNReal.ofReal_mul (by positivity)]
          refine (ENNReal.ofReal_le_ofReal (tail_pointwise hs hα h)).trans ?_
          rw [ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_right ?_ _
          rcases le_or_gt t 1 with h1 | h1
          · rw [indicator_of_mem (show t ∈ Ioc s 1 from ⟨h, h1⟩)]
            refine le_add_right (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)))
            exact neg_nonpos.2 (by positivity)
          · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
            have h2 : t ≤ t ^ α := by simpa using Real.rpow_le_rpow_of_exponent_le h1.le (show (1 : ℝ) ≤ α by linarith)
            exact (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ h1.le)).trans (Real.exp_le_exp.2 (neg_le_neg h2))
        · rw [tailProfile, indicator_of_notMem h, mul_zero]; exact zero_le
    _ = .ofReal (9 * s ^ (3 - 2 * α)) * ((∫⁻ t in Ioc s 1, .ofReal t⁻¹) + 1) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm, lintegral_exp, setLIntegral_indicator measurableSet_Ioc,
          inter_eq_left.2 fun t ht => mem_Ioi.2 (hs.trans ht.1)]
    _ ≤ .ofReal (9 * s ^ (3 - 2 * α)) * .ofReal (Real.posLog (1 / s) + 1) := by
        rw [ENNReal.ofReal_add Real.posLog_nonneg zero_le_one, ENNReal.ofReal_one]
        exact mul_le_mul_right (add_le_add_left (lintegral_inv_le hs) 1) _
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]

/-- The integrand is at most the sum of three radial functions. -/
private theorem singleIntegrand_le {α : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) {q₁ : Space} {s : ℝ} (hs : 0 < s) (hq : ‖q₁‖ = 2 * s) (q : Space) :
    ENNReal.ofReal (singleIntegrand α q₁ q) ≤
      .ofReal (s ^ (-α)) * ballProfile s α ‖q‖ + .ofReal (s ^ (-α)) * ballProfile s α ‖q₁ + q‖ + tailProfile s α ‖q‖ := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hform : singleIntegrand α q₁ q = Real.exp (-‖q‖ ^ α) * (‖q‖ ^ (-α) * ‖q₁ + q‖ ^ (-α)) := by
    rw [singleIntegrand, Real.rpow_neg (norm_nonneg _), Real.rpow_neg (norm_nonneg _), ← mul_inv, div_eq_mul_inv]
  have hexp : Real.exp (-‖q‖ ^ α) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have htri : ‖q₁‖ ≤ ‖q₁ + q‖ + ‖q‖ := by simpa using norm_sub_le (q₁ + q) q
  have htri' : ‖q‖ ≤ ‖q₁ + q‖ + ‖q₁‖ := by simpa using norm_sub_le (q₁ + q) q₁
  rw [hform]
  rcases le_or_gt ‖q‖ s with h1 | h1
  · refine le_add_right (le_add_right ?_)
    rw [ballProfile, indicator_of_mem (mem_Iic.2 h1), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (by positivity) hexp).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hs (by linarith) (by linarith)) (by positivity)
  rcases le_or_gt ‖q₁ + q‖ s with h2 | h2
  · refine le_add_right (le_add_left ?_)
    rw [ballProfile, indicator_of_mem (mem_Iic.2 h2), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (by positivity) hexp).trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hs h1.le (by linarith)) (by positivity)
  · refine le_add_left ?_
    rw [tailProfile, indicator_of_mem (mem_Ioi.2 h1)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq0 : 0 < ‖q‖ := hs.trans h1
    have h3 : ‖q₁ + q‖ ^ (-α) ≤ 9 * ‖q‖ ^ (-α) := by
      calc ‖q₁ + q‖ ^ (-α) ≤ (‖q‖ / 3) ^ (-α) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = 3 ^ α * ‖q‖ ^ (-α) := by
          rw [div_eq_mul_inv, Real.mul_rpow hq0.le (by norm_num), Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), inv_inv, mul_comm]
        _ ≤ 9 * ‖q‖ ^ (-α) := by
          gcongr
          calc (3 : ℝ) ^ α ≤ 3 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.2])
            _ = 9 := by norm_num
    calc _ ≤ Real.exp (-‖q‖ ^ α) * (‖q‖ ^ (-α) * (9 * ‖q‖ ^ (-α))) := by gcongr
      _ = 9 * (Real.exp (-‖q‖ ^ α) * (‖q‖ ^ (-α) * ‖q‖ ^ (-α))) := by ring
      _ = _ := by rw [← Real.rpow_add hq0]; congr 3; ring

private theorem measurable_singleIntegrand (α : ℝ) (q₁ : Space) : Measurable (singleIntegrand α q₁) := by unfold singleIntegrand; fun_prop

private theorem singleIntegrand_nonneg (α : ℝ) (q₁ q : Space) : 0 ≤ singleIntegrand α q₁ q := by unfold singleIntegrand; positivity

/-- The bound in terms of `s = |q₁|/2`. -/
private theorem lintegral_single_le {α : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) {q₁ : Space} {s : ℝ} (hs : 0 < s) (hq : ‖q₁‖ = 2 * s) :
    ∫⁻ q, .ofReal (singleIntegrand α q₁ q) ≤ .ofReal (4 * Real.pi * (s ^ (3 - 2 * α) * (11 + 9 * Real.posLog (1 / s)))) := by
  have hb : Measurable fun q : Space => ballProfile s α ‖q‖ := (measurable_ballProfile s α).comp measurable_norm
  have hb' : Measurable fun q : Space => ballProfile s α ‖q₁ + q‖ := (measurable_ballProfile s α).comp (by fun_prop)
  have hball : ENNReal.ofReal (s ^ (-α)) * ∫⁻ q : Space, ballProfile s α ‖q‖ ≤ .ofReal (4 * Real.pi * s ^ (3 - 2 * α)) := by
    refine (mul_le_mul_right (lintegral_ballProfile_le hs (by linarith [hα.2])) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.rpow_add hs]
    apply le_of_eq; congr 3; ring
  have hL : 0 ≤ Real.posLog (1 / s) := Real.posLog_nonneg
  refine (lintegral_mono (singleIntegrand_le hα hs hq)).trans ?_
  have hsum : Measurable fun q : Space => ENNReal.ofReal (s ^ (-α)) * ballProfile s α ‖q‖ + .ofReal (s ^ (-α)) * ballProfile s α ‖q₁ + q‖ :=
    (hb.const_mul _).add (hb'.const_mul _)
  rw [lintegral_add_left hsum, lintegral_add_left (hb.const_mul _), lintegral_const_mul _ hb, lintegral_const_mul _ hb',
    lintegral_add_left_eq_self (fun q : Space => ballProfile s α ‖q‖) q₁]
  refine (add_le_add (add_le_add hball hball) (lintegral_tailProfile_le hs hα.1)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq; congr 1; ring

end GammaConstant

open GammaConstant

theorem upperConstantSingle : Phi44Eps.UpperConstant.partSingle.Stmt := by
  refine ⟨160 * Real.pi, fun α hα q₁ hq₁ => ?_⟩
  have hr : 0 < ‖q₁‖ := norm_pos_iff.2 hq₁
  have h := lintegral_single_le hα (half_pos hr) (q₁ := q₁) (by ring)
  have hL : 0 ≤ Real.posLog (1 / ‖q₁‖) := Real.posLog_nonneg
  have h1 : Real.posLog (1 / (‖q₁‖ / 2)) ≤ 1 + Real.posLog (1 / ‖q₁‖) := by
    have h2 := Real.posLog_nat_mul (n := 2) (x := 1 / ‖q₁‖)
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [show 1 / (‖q₁‖ / 2) = ((2 : ℕ) : ℝ) * (1 / ‖q₁‖) by push_cast; field_simp]
    push_cast at h2 ⊢
    linarith
  have h4 : (‖q₁‖ / 2) ^ (3 - 2 * α) ≤ 2 * ‖q₁‖ ^ (3 - 2 * α) := by
    rw [div_eq_mul_inv, Real.mul_rpow hr.le (by norm_num), Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_comm]
    gcongr
    calc (2 : ℝ) ^ (-(3 - 2 * α)) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.2])
      _ = 2 := by norm_num
  have hL' : 0 ≤ Real.posLog (1 / (‖q₁‖ / 2)) := Real.posLog_nonneg
  have hbound : 4 * Real.pi * ((‖q₁‖ / 2) ^ (3 - 2 * α) * (11 + 9 * Real.posLog (1 / (‖q₁‖ / 2)))) ≤
      160 * Real.pi * ‖q₁‖ ^ (3 - 2 * α) * (1 + Real.posLog (1 / ‖q₁‖)) := by
    calc _ ≤ 4 * Real.pi * (2 * ‖q₁‖ ^ (3 - 2 * α) * (20 * (1 + Real.posLog (1 / ‖q₁‖)))) := by gcongr; linarith
      _ = _ := by ring
  have hm := (measurable_singleIntegrand α q₁).aestronglyMeasurable (μ := volume)
  have hnn : 0 ≤ᵐ[volume] singleIntegrand α q₁ := Filter.Eventually.of_forall (singleIntegrand_nonneg α q₁)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (ENNReal.ofReal_le_ofReal hbound))

end Phi44Eps.Proofs
