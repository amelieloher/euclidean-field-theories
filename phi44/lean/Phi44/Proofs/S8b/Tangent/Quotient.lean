module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Phi44.Proofs.S8b.Shoot.StepRatios
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! The quotient of the derivative and coupling factors, paper line 2383. -/

namespace Phi44.Proofs

open Finset
open scoped BigOperators

private theorem tangent_log_quotient {gm z e : ℕ → ℝ} {i n : ℕ} (hi : i ≤ n)
    (hg : ∀ k ≤ n, 0 < gm k) (hz : ∀ k ≤ n, 0 < z k)
    (hstep : ∀ k, i ≤ k → k < n →
      |Real.log (z (k + 1) / z k) - Real.log (gm (k + 1) / gm k) / 3| ≤ e k) :
    |Real.log (z n * gm i ^ (1 / 3 : ℝ) / (z i * gm n ^ (1 / 3 : ℝ)))| ≤
      ∑ k ∈ Finset.Ico i n, e k := by
  let L (k : ℕ) := Real.log (z k) - Real.log (gm k) / 3
  have he (k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) :
      Real.log (z k / z l) - Real.log (gm k / gm l) / 3 = L k - L l := by
    rw [Real.log_div (hz k hk).ne' (hz l hl).ne', Real.log_div (hg k hk).ne' (hg l hl).ne']
    dsimp only [L]
    ring
  have hcore : Real.log (z n * gm i ^ (1 / 3 : ℝ) / (z i * gm n ^ (1 / 3 : ℝ))) = L n - L i := by
    rw [Real.log_div (mul_pos (hz n le_rfl) (Real.rpow_pos_of_pos (hg i hi) _)).ne'
      (mul_pos (hz i hi) (Real.rpow_pos_of_pos (hg n le_rfl) _)).ne',
      Real.log_mul (hz n le_rfl).ne' (Real.rpow_pos_of_pos (hg i hi) _).ne',
      Real.log_mul (hz i hi).ne' (Real.rpow_pos_of_pos (hg n le_rfl) _).ne',
      Real.log_rpow (hg i hi), Real.log_rpow (hg n le_rfl)]
    dsimp only [L]
    ring
  rw [hcore, ← sum_Ico_sub L hi]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  obtain ⟨hik, hkn⟩ := mem_Ico.mp hk
  rw [← he (k + 1) k hkn hkn.le]
  exact hstep k hik hkn

/-- The two step ratios have cancelling linear terms, so their relative
error after summation is quadratic in the intermediate couplings. -/
public theorem tangent_quotient {gm z β : ℕ → ℝ} {i n : ℕ} {D E P Q B : ℝ}
    (hi : i ≤ n) (hg : ∀ k ≤ n, 0 < gm k) (hz : ∀ k ≤ n, 0 < z k)
    (hstep : ∀ k, i ≤ k → k < n →
      let p := gm (k + 1) / gm k - 1
      let q := z (k + 1) / z k - 1
      |p| ≤ 1 / 2 ∧ |q| ≤ 1 / 2 ∧ |p| ≤ P * gm k ∧ |q| ≤ Q * gm k ∧
      |p + β k * gm k| ≤ D * gm k ^ 2 ∧ |q + β k * gm k / 3| ≤ E * gm k ^ 2)
    (hsum : ∑ k ∈ Finset.Ico i n, gm k ^ 2 ≤ B * gm i)
    (hL : 0 ≤ E + D / 3 + 2 * Q ^ 2 + 2 * P ^ 2 / 3)
    (hsmall : (E + D / 3 + 2 * Q ^ 2 + 2 * P ^ 2 / 3) * B * gm i ≤ 1) :
    |z n * gm i ^ (1 / 3 : ℝ) / (z i * gm n ^ (1 / 3 : ℝ)) - 1| ≤
      2 * ((E + D / 3 + 2 * Q ^ 2 + 2 * P ^ 2 / 3) * B) * gm i := by
  let L := E + D / 3 + 2 * Q ^ 2 + 2 * P ^ 2 / 3
  let R := z n * gm i ^ (1 / 3 : ℝ) / (z i * gm n ^ (1 / 3 : ℝ))
  have hR : 0 < R :=
    div_pos (mul_pos (hz n le_rfl) (Real.rpow_pos_of_pos (hg i hi) _))
      (mul_pos (hz i hi) (Real.rpow_pos_of_pos (hg n le_rfl) _))
  have hlog : |Real.log R| ≤ L * B * gm i := by
    refine (tangent_log_quotient hi hg hz (e := fun k => L * gm k ^ 2) ?_).trans ?_
    · intro k hik hkn
      obtain ⟨hp, hq, hp₁, hq₁, hp₂, hq₂⟩ := hstep k hik hkn
      have hh := (shooting_step_ratios (hg k hkn.le) (a := 0) le_rfl hp hq hp₁ hq₁
        (by rwa [add_zero]) (by rwa [add_zero])).2
      simpa only [add_sub_cancel, add_zero, L] using hh
    · rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum hL
  have hs : |Real.log R| ≤ 1 := hlog.trans hsmall
  have h := Real.abs_exp_sub_one_le (x := Real.log R) hs
  rw [Real.exp_log hR] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

end Phi44.Proofs
