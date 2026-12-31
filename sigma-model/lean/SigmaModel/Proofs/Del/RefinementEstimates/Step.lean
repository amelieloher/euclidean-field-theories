module

public import SigmaModel.Statements.Del.RefinementPieces
import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# DelRefinementEstimates: one-step chord control
Comparison of a sample with the linear predictor, P2:L4424–4435.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact

/-- An output cutoff bounds every coarse chord by the common chord margin. -/
theorem chord_le_margin {n R : ℕ} [NeZero R] {q : Config (Site R R) n} {rate T τ : ℝ}
    (hτ : 0 ≤ τ) (hT : 8*T ≤ τ^p) (hq : Ecut rate q < 8*T) (e : Bond R) :
    chord q e ≤ τ := by
  have ht : 0 < p := by norm_num [p]
  exact le_of_not_gt fun hc =>
    (Real.rpow_lt_rpow hτ hc ht).not_ge
      ((CompactMargins.chord_pow_le_Ecut q rate e).trans (hq.le.trans hT))

/-- The error to the linear prediction costs twice its sitewise bound on a bond. -/
theorem chord_of_prediction {g : Grid} {n : ℕ} {U : Config g.X n}
    {P : g.X → Amb n} {a b : ℝ} (e : Bond g.fine) (hP : ‖P e.1 - P e.tip‖ ≤ a)
    (h₀ : ‖(U e.1 : Amb n) - P e.1‖ ≤ b) (h₁ : ‖(U e.tip : Amb n) - P e.tip‖ ≤ b) :
    chord U e ≤ a + 2*b := by
  have he : ((U e.1 : Amb n) - U e.tip) =
      ((U e.1 : Amb n) - P e.1) + (P e.1 - P e.tip) + (P e.tip - U e.tip) := by abel
  unfold chord
  rw [he]
  linarith [norm_add_le (((U e.1 : Amb n) - P e.1) + (P e.1 - P e.tip))
    (P e.tip - U e.tip), norm_add_le ((U e.1 : Amb n) - P e.1) (P e.1 - P e.tip),
    hP, h₀, (norm_sub_rev _ _).trans_le h₁]

/-- The quadratic correction and the accuracy error fit inside the next chord budget. -/
theorem chord_budget_step {q τ A Q d e : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hτ : 0 ≤ τ) (hQ : 0 ≤ Q)
    (hA : A ≤ q/3) (hsmall : Q*τ/q+2*τ ≤ 2/3) (j : ℕ)
    (hd₀ : 0 ≤ d) (hd : d ≤ τ*q^j) (he : e ≤ τ^2*q^(j+1)) :
    A*d + Q*d^2 + 2*e ≤ τ*q^(j+1) := by
  have hqpow : 0 ≤ q^j := by positivity
  have hpow₁ : q^j ≤ 1 := pow_le_one₀ hq.le hq₁
  have hlin : A*d ≤ (q/3)*(τ*q^j) :=
    mul_le_mul hA hd hd₀ (by positivity)
  have hquad : Q*d^2 ≤ Q*τ/q*(τ*q^(j+1)) := by
    have hdsq := pow_le_pow_left₀ hd₀ hd 2
    have hpow₂ : (q^j)^2 ≤ q^j := by nlinarith [mul_nonneg hqpow (sub_nonneg.mpr hpow₁)]
    calc
      _ ≤ Q*(τ*q^j)^2 := mul_le_mul_of_nonneg_left hdsq hQ
      _ = Q*τ^2*(q^j)^2 := by ring
      _ ≤ Q*τ^2*q^j := mul_le_mul_of_nonneg_left hpow₂ (by positivity)
      _ = _ := by rw [pow_succ' q j]; field_simp
  have hscale := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ τ*q^(j+1) by positivity)
  nlinarith [show (q/3)*(τ*q^j) = τ*q^(j+1)/3 by rw [pow_succ]; ring]

end SigmaModel.DelRefinementEstimates
