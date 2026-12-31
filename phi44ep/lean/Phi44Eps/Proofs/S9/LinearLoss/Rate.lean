module

public import Phi44Eps.Statements.S9.Transfer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The loss in the propagation

Paper `paper/phi44eps.tex`, lines 3190 and 3288. The loss is at least
`α - 1/50`; together with the propagation of Lemma 9.11 this gives a
positive exponent for every order at least three.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearLoss

/-- The factor in e.src.transfer is bounded by the power given by a lower bound
on the loss. -/
theorem lossFactor_le_power {κ : ℝ → ℝ} {a b k : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hc : ContinuousOn κ (Set.Icc a b))
    (hk : ∀ u ∈ Set.Icc a b, k ≤ κ u) :
    lossFactor κ a b ≤ (a / b) ^ k := by
  have hb := ha.trans_le hab
  have hdiv : ContinuousOn (fun u => κ u / u) (Set.Icc a b) :=
    hc.div continuousOn_id (fun u hu => (ha.trans_le hu.1).ne')
  have hconst : ContinuousOn (fun u : ℝ => k * u⁻¹) (Set.Icc a b) :=
    continuousOn_const.mul (continuousOn_inv₀.mono fun u hu => (ha.trans_le hu.1).ne')
  rw [← Set.uIcc_of_le hab] at hdiv hconst
  have hmon := intervalIntegral.integral_mono_on (μ := volume) hab hconst.intervalIntegrable hdiv.intervalIntegrable
    (fun u hu => by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hk u hu) (ha.trans_le hu.1).le)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb] at hmon
  unfold lossFactor
  rw [Real.rpow_def_of_pos (div_pos ha hb), Real.exp_le_exp]
  rw [Real.log_div ha.ne' hb.ne']
  rw [Real.log_div hb.ne' ha.ne'] at hmon
  linarith

/-- The exponent in line 3288 for situation (b). -/
theorem half_le_loss_rate {ε : ℝ} (_hε : 0 ≤ ε) (hε' : ε ≤ 1 / 10)
    {l : ℕ} (hl : 3 ≤ l) :
    1 / 2 ≤ pathExponent ε * l - 3 + alphaExp ε - 1 / 50 := by
  have ht : 0 ≤ pathExponent ε := by
    unfold pathExponent alphaExp
    linarith
  have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have h := mul_le_mul_of_nonneg_left hl' ht
  unfold pathExponent alphaExp at *
  linarith

/-- At every positive order the propagation exponent with the loss is at least −3. -/
theorem neg_three_le_loss_rate {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 10)
    (l : ℕ) : -3 ≤ pathExponent ε * l - 3 + alphaExp ε - 1 / 50 := by
  have ht : 0 ≤ pathExponent ε := by
    unfold pathExponent alphaExp
    linarith
  have h := mul_nonneg ht (Nat.cast_nonneg (α := ℝ) l)
  unfold alphaExp
  linarith

end Phi44Eps.Proofs.LinearLoss
