module

public import Phi44Eps.Statements.S9.Transfer
public import Phi44Eps.Statements.S9.LinearEquation
import Phi44Eps.Proofs.S9.LinearEquation.Combine
import Phi44Eps.Proofs.S9.LinearEquation.Orders
import Phi44Eps.Proofs.S9.LinearEquation.Laws
import Phi44Eps.Proofs.S9.LinearEquation.PathData
import Phi44Eps.Proofs.S9.LinearEquation.Forcing
import Phi44Eps.Proofs.S9.LinearEquation.ErrorBound

/-!
# The linear equation: Theorem 9.10, situation (a)

Paper `paper/phi44eps.tex`, lines 3141–3154 and 3243–3322 (`t.src.linear`). The formula e.src.transfer (`SourceTransfer.partTwoLaws`) and the values of forms at integrals of unit tests (`JetSeriesIntegral`) are hypotheses.

* `Forcing`, `ErrorBound`: the forcing and the error term at each length (Step 1).
* `Orders`: one order, along the backward path (Steps 2–4); `Combine`: all orders and all lengths (Step 5).
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LinearEq

variable {l : ℕ}

/-- The forcing and the error, for all orders `1 ≤ ℓ ≤ 8` with one constant. -/
private theorem exists_all_forcing {c : ℝ} (hc : 0 < c) (K : ℝ) (hK : 0 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {r : ℝ} (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space), JetSeriesIntegral.Stmt →
    ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsGoodLength ε N g lam r → HasCumulants ε N g lam r K c → ∀ l, 1 ≤ l → l ≤ 8 → HasForcingBound ε N g lam O C l r := by
  have h1 (l : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ l → l ≤ 8 → ∀ {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {r : ℝ} (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space), JetSeriesIntegral.Stmt →
      ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsGoodLength ε N g lam r → HasCumulants ε N g lam r K c → HasForcingBound ε N g lam O C l r) := by
    by_cases hl : 1 ≤ l ∧ l ≤ 8
    · obtain ⟨C₁, hC₁, k1⟩ := exists_forcing_bound hl.1 hl.2 K hK
      obtain ⟨C₂, hC₂, k2⟩ := exists_error_bound hl.1 hl.2 hc K hK
      refine ⟨C₁ + C₂, by positivity, fun _ _ {ε N g lam r} O HJ hε H hC => ?_⟩
      obtain ⟨G₁, m1, i1, b1, e1⟩ := k1 O HJ hε H hC
      obtain ⟨G₂, m2, i2, b2, e2⟩ := k2 O HJ hε H hC
      refine ⟨fun b => G₁ b + G₂ b, m1.add m2, fun b x => by dsimp only; rw [i1 b x, i2 b x], b1.add b2 m1 m2, ?_⟩
      rw [mass_add m1, bracket, mul_add]
      refine add_le_add (e1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)) (e2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _))
    · exact ⟨0, le_rfl, fun h1 h2 => (hl ⟨h1, h2⟩).elim⟩
  choose C hC h using h1
  refine ⟨1 + ∑ l ∈ range 9, C l, by linarith [sum_nonneg fun l (_ : l ∈ range 9) => hC l], fun {ε N g lam r} O HJ hε H hH l hl hl8 => ?_⟩
  obtain ⟨G, m, i, b, e⟩ := h l hl hl8 O HJ hε H hH
  refine ⟨G, m, i, b, e.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)⟩
  have := single_le_sum (f := C) (fun l _ => hC l) (mem_range.2 (by omega : l < 9))
  linarith

/-- A rate `c ≤ 1/4` with `ϱ^c ≥ 1/2`. -/
private theorem exists_rate_half {ϱ : ℝ} (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 1 / 2 ≤ ϱ ^ c := by
  have h0 : 0 ≤ -Real.log ϱ := neg_nonneg.2 (Real.log_nonpos hϱ.le hϱ1)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (1 / 4) (Real.log 2 / (-Real.log ϱ + 1)), by positivity, min_le_left _ _, ?_⟩
  set c := min (1 / 4) (Real.log 2 / (-Real.log ϱ + 1))
  have hc : c * (-Real.log ϱ + 1) ≤ Real.log 2 := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have hc0 : 0 ≤ c := by positivity
  rw [Real.rpow_def_of_pos hϱ, one_div, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_neg]
  exact Real.exp_le_exp.2 (by nlinarith)

private theorem rate_le {c x : ℝ} (hc : c ≤ 1 / 4) (hx : 0 < x) (hx1 : x ≤ 1) : x ^ (1 / 4 : ℝ) ≤ x ^ c := Real.rpow_le_rpow_of_exponent_ge hx hx1 hc

end LinearEq

open LinearEq

/-- **Theorem 9.10, The linear equation, situation (a)** (`t.src.linear`), from the formula e.src.transfer and the values of forms at integrals of unit tests. -/
theorem linearEquationTwoLaws_of (h1 : Phi44Eps.SourceTransfer.partTwoLaws.Stmt) (h2 : Phi44Eps.JetSeriesIntegral.Stmt) : Phi44Eps.LinearEquation.partTwoLaws.Stmt := by
  filter_upwards [exists_laws, exists_hasTransfer h1] with Cw ⟨c₁, hc₁, K, X, hL⟩ ⟨c₂, hc₂, B, D, hT⟩
  obtain ⟨C₀, hC₀, hF⟩ := exists_all_forcing hc₁ (max K 0) (le_max_right _ _)
  obtain ⟨C₁, hC₁, ϱ, hϱ, hϱ1, hO⟩ := exists_orders hc₂ B D hC₀
  obtain ⟨C, hC, gw₀, hgw₀, hcomb⟩ := exists_combine 8 hC₁
  obtain ⟨c, hc, hc4, hhalf⟩ := exists_rate_half hϱ hϱ1
  refine ⟨c, hc, C, ((hL.and hT).and (forStaticConstants_bounds Cw one_pos (fun _ _ => hgw₀) fun _ _ => 0)).mono ?_⟩
  rintro S - ⟨⟨⟨ε₁, hε₁, hL⟩, ε₂, hε₂, hT⟩, -, ⟨-, hgw⟩, -⟩
  refine ⟨min (min ε₁ ε₂) (1 / 10), by positivity, fun ε h0 hε N g lam O R₀ R₁ hS => ?_⟩
  have hε1 : ε < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε < ε₂ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε ≤ 1 / 10 := hε.le.trans (min_le_right _ _)
  obtain ⟨hR₀, hlen⟩ := hL ε h0 hε1 N g lam O R₀ R₁ hS
  have hgood (r : ℝ) (hr : R₀ ≤ r) (hr1 : ENNReal.ofReal r < R₁) := (hlen r hr hr1).1
  obtain ⟨hgap, hstep⟩ := hO (O := O) h2 h0 hε3 hR₀ hgood (fun R' R hR' hR hR1 => hT ε h0 hε2 N g lam O R₀ R₁ hS hR₀ R' R hR' hR hR1 (hgood R (hR'.trans hR) hR1)) fun l hl hl8 r hr hr1 => by
    have hH := (hlen r hr hr1).2.1
    rw [← max_eq_left hH.nonneg] at hH
    exact hF O h2 ⟨h0, by linarith⟩ (hgood r hr hr1) hH l hl hl8
  refine hcomb (by norm_num) hR₀ hc.le hϱ hϱ1 hhalf hgw (fun r hr hr1 => ⟨(hlen r hr hr1).2.1.coupling_nonneg, (hlen r hr hr1).2.2.1⟩) (fun R _ hR1 => ?_) (fun l hl hl8 R hR hR1 => ?_) hstep
  · exact ⟨ENNReal.ofReal X, ENNReal.ofReal_ne_top, fun r hr l hl hl8 => (hlen r hr.1 ((ENNReal.ofReal_le_ofReal hr.2).trans_lt hR1)).2.2.2 l hl hl8⟩
  · have hR0 := hR₀.trans_le hR
    refine (hgap l hl hl8 R hR hR1).trans (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (mul_le_mul_right (iSup₂_mono fun r hr => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _))
    · exact mul_le_mul_of_nonneg_left (rate_le hc4 (div_pos hR₀ hR0) ((div_le_one hR0).2 hR)) (by linarith)
    · exact rate_le hc4 (div_pos (hR₀.trans_le hr.1) hR0) ((div_le_one hR0).2 hr.2)

end Phi44Eps.Proofs
