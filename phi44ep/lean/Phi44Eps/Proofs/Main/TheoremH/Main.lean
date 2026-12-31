module

public import Phi44Eps.Statements.P1b.ExponentValueStmt
public import Phi44Eps.Statements.S19.ExponentStatements
public import Phi44Eps.Statements.S20.BlockStatement
import Phi44Eps.Proofs.Closed.ProofsExponentLowerBoundBound
import Phi44Eps.Proofs.Main.TheoremG.Main
import Phi44Eps.Proofs.S19.Constant.Value
import Phi44Eps.Proofs.S19.Upper.Main

/-!
# Theorem H: the value of the exponent

Paper `paper/phi44eps.tex`.

* `exponentUpperBoundExponent`: `γ(ε) ≤ γ₂ε² + Cε²/log(1/ε)`, the second sentence of Proposition 19.1 (line 8013; proof at line 8600).
* `exponentLowerBoundExponent`: `γ(ε) ≥ γ₂ε² - Cε^{2+c}`, the second sentence of Proposition 20.1 (line 8607; proof at line 8778). The bound for `log a(κ)` is divided by `log L(κ)`, which tends to infinity, and Theorem G
  gives the limit of the quotient.
* `dynamicExponentValue`: Theorem H (lines 397–412; proof at lines 8781–8783). The two bounds are combined with `ε^c log(1/ε) ≤ 1/c`, and the integral and the digits of `γ₂` are those of Lemma 19.2.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

/-- **Proposition 19.1, Upper bound for the exponent**, the second sentence (`Phi44Eps.ExponentUpperBound.partExponent.Stmt`; paper, `p.upper`, line 8013). -/
theorem exponentUpperBoundExponent : Phi44Eps.ExponentUpperBound.partExponent.Stmt :=
  ExponentUpperBound.partExponent_of dynamicExponentExists exponentUpperBoundGrowth

/-- **Proposition 20.1, Lower bound for the exponent**, the second sentence (`Phi44Eps.ExponentLowerBound.partExponent.Stmt`; paper, `p.lower`, line 8607). -/
theorem exponentLowerBoundExponent : Phi44Eps.ExponentLowerBound.partExponent.Stmt := by
  obtain ⟨ε₀, h0, hG⟩ := dynamicExponentExists
  obtain ⟨c, C, ε₁, hc, h1, h⟩ := exponentLowerBoundBound
  refine ⟨c, C, min ε₀ ε₁, hc, lt_min h0 h1, fun ε he => ?_⟩
  obtain ⟨hW, hG⟩ := hG ε ⟨he.1, he.2.trans_le (min_le_left _ _)⟩
  refine ⟨hW, ?_⟩
  obtain ⟨-, ⟨Ω, _, P, W, φ, hP, hφ⟩, hG⟩ := hG 1 one_pos ENNReal.one_lt_top
  obtain ⟨-, hL, hlim, -⟩ := hG Ω P W φ hφ
  obtain ⟨Cg, h⟩ := h ε ⟨he.1, he.2.trans_le (min_le_right _ _)⟩ 1 one_pos ENNReal.one_lt_top
  have hlog := Real.tendsto_log_atTop.comp hL
  have h3 := ((tendsto_const_nhds (x := Cg)).div_atTop hlog).const_sub (gammaTwo * ε ^ 2 - C * ε ^ (2 + c))
  rw [sub_zero] at h3
  refine le_of_tendsto_of_tendsto h3 hlim ?_
  filter_upwards [hlog.eventually_gt_atTop 0, (h Ω P W φ hφ).2] with κ h4 h5
  simp only [Function.comp_apply] at h4 ⊢
  rwa [le_div_iff₀ h4, sub_mul, div_mul_cancel₀ _ h4.ne']

/-- `ε^{2+c} ≤ c⁻¹ ε²/log(1/ε)` (line 8782: "Since `ε^c log(1/ε) ≤ C`"). -/
private theorem rpow_two_add_le {c ε : ℝ} (hc : 0 < c) (h0 : 0 < ε) (h1 : ε < 1) : ε ^ (2 + c) ≤ c⁻¹ * (ε ^ 2 / Real.log (1 / ε)) := by
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div h0 h1)
  have h2 := Real.log_le_rpow_div (one_div_pos.2 h0).le hc
  rw [one_div, Real.inv_rpow h0.le, ← one_div] at h2
  have hp : 0 < ε ^ c := Real.rpow_pos_of_pos h0 c
  have h3 : ε ^ c * Real.log (1 / ε) ≤ c⁻¹ := by
    calc ε ^ c * Real.log (1 / ε) ≤ ε ^ c * ((ε ^ c)⁻¹ / c) := mul_le_mul_of_nonneg_left h2 hp.le
      _ = c⁻¹ := by field_simp
  rw [Real.rpow_add h0, Real.rpow_two, ← mul_div_assoc, le_div_iff₀ hlog]
  calc ε ^ 2 * ε ^ c * Real.log (1 / ε) = ε ^ 2 * (ε ^ c * Real.log (1 / ε)) := mul_assoc _ _ _
    _ ≤ ε ^ 2 * c⁻¹ := mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)
    _ = c⁻¹ * ε ^ 2 := mul_comm _ _

/-- **Theorem H**, the value of the exponent (`Phi44Eps.DynamicExponentValue.Stmt`; paper, `t.value`, line 397). -/
theorem dynamicExponentValue : Phi44Eps.DynamicExponentValue.Stmt := by
  obtain ⟨hint, -, -, -, hd1, hd2⟩ := upperConstantValue
  refine ⟨hint, hd1, hd2, ?_⟩
  obtain ⟨C, hC, ε₁, h1, hU⟩ := exponentUpperBoundExponent
  obtain ⟨c, C', ε₂, hc, h2, hL⟩ := exponentLowerBoundExponent
  refine ⟨C + |C'| * c⁻¹, by positivity, min ε₁ ε₂, ⟨lt_min h1.1 h2, (min_le_left _ _).trans_lt h1.2⟩, fun ε he => ?_⟩
  obtain ⟨hW, hU⟩ := hU ε ⟨he.1, he.2.trans_le (min_le_left _ _)⟩
  have hL := (hL ε ⟨he.1, he.2.trans_le (min_le_right _ _)⟩).2
  have hε1 : ε < 1 := he.2.trans_le ((min_le_left _ _).trans h1.2.le)
  have hq : 0 ≤ ε ^ 2 / Real.log (1 / ε) := div_nonneg (sq_nonneg ε) (Real.log_pos (one_lt_one_div he.1 hε1)).le
  have h3 : C' * ε ^ (2 + c) ≤ |C'| * c⁻¹ * (ε ^ 2 / Real.log (1 / ε)) := by
    calc C' * ε ^ (2 + c) ≤ |C'| * ε ^ (2 + c) := mul_le_mul_of_nonneg_right (le_abs_self C') (Real.rpow_pos_of_pos he.1 _).le
      _ ≤ |C'| * (c⁻¹ * (ε ^ 2 / Real.log (1 / ε))) := mul_le_mul_of_nonneg_left (rpow_two_add_le hc he.1 hε1) (abs_nonneg C')
      _ = _ := (mul_assoc _ _ _).symm
  have h4 : 0 ≤ |C'| * c⁻¹ * (ε ^ 2 / Real.log (1 / ε)) := mul_nonneg (by positivity) hq
  have h5 : 0 ≤ C * (ε ^ 2 / Real.log (1 / ε)) := mul_nonneg hC.le hq
  rw [mul_div_assoc] at hU
  refine ⟨hW, ?_⟩
  rw [dynamicExponent, add_sub_add_left_eq_sub, add_mul, abs_le]
  constructor <;> linarith only [hU, hL, h3, h4, h5]

end Phi44Eps.Proofs
