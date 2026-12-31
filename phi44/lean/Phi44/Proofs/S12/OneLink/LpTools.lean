module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Two small tools for the `L⁸` estimates of Lemma 12.1

* `oneLink_eLpNorm_eight_le`: the `L⁸` norm of a nonnegative function is at most `B` if the integral of its eighth power is
  at most `B⁸`;
* `oneLink_exp_jensen`: `exp(∑ ω_i s_i) ≤ 1 + ∑ ω_i exp(s_i)` for weights `ω_i ≥ 0` of sum at most `1`.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

public theorem oneLink_eLpNorm_eight_le {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} (f : α → ℝ)
    (hm : AEStronglyMeasurable f μ) (hf0 : ∀ x, 0 ≤ f x) (hint : Integrable (fun x => f x ^ 8) μ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫ x, f x ^ 8 ∂μ ≤ B ^ 8) : eLpNorm f 8 μ ≤ ENNReal.ofReal B := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm]
  have h8 : (8 : ℝ≥0∞).toReal = 8 := by norm_num
  rw [h8]
  have e1 : ∫⁻ x, ‖f x‖ₑ ^ (8 : ℝ) ∂μ = ENNReal.ofReal (∫ x, f x ^ 8 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal (hf0 x), ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by norm_num)]
    norm_cast
  rw [e1]
  calc ENNReal.ofReal (∫ x, f x ^ 8 ∂μ) ^ (1 / (8 : ℝ)) ≤ ENNReal.ofReal (B ^ 8) ^ (1 / (8 : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by norm_num)
    _ = ENNReal.ofReal B := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_natCast B 8,
          ← Real.rpow_mul hB]
        norm_num

public theorem oneLink_exp_jensen {ι : Type*} [Fintype ι] (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (h1 : ∑ i, ω i ≤ 1)
    (s : ι → ℝ) : Real.exp (∑ i, ω i * s i) ≤ 1 + ∑ i, ω i * Real.exp (s i) := by
  classical
  let w : Option ι → ℝ := fun o => o.elim (1 - ∑ i, ω i) ω
  let p : Option ι → ℝ := fun o => o.elim 0 s
  have hw0 : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ w o := by
    intro o _
    cases o with
    | none => simp only [w, Option.elim]; linarith
    | some i => exact hω i
  have hw1 : ∑ o ∈ (Finset.univ : Finset (Option ι)), w o = 1 := by
    rw [Fintype.sum_option]; simp only [w, Option.elim]; ring
  have := convexOn_exp.map_sum_le hw0 hw1 (fun o _ => Set.mem_univ (p o))
  rw [Fintype.sum_option, Fintype.sum_option] at this
  simp only [w, p, Option.elim, smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
  have h2 : ∑ i, ω i ≥ 0 := Finset.sum_nonneg fun i _ => hω i
  linarith

end Phi44.Proofs
