module

public import Phi44Eps.Statements.S17.LowerJunction
import Phi44Eps.Proofs.S17.Lower.Inputs
import Phi44Eps.Proofs.S17.Lower.Step

/-!
# The lower junction

Paper `paper/phi44eps.tex`, Proposition 17.1 (`p.junc.lower`, line 6897), proof at lines 6967–7078. The inputs hold with constants that are chosen before `k` and `Λ`. Then `Λ` is large and `δ`, `ḡ` are small, and the induction on the
scale (`Lower.claim_step`, `Lower.claim_all`) gives the proposition.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace Lower

/-- `δ Λ² ≤ 1`, since `δ = Λ^{-k}` with `k ≥ 2`. -/
private theorem forJunctionSettings_slope (K : GoodTorusConstants) : ForJunctionSettings K fun J _ _ => J.slope * J.Λ ^ 2 ≤ 1 := by
  refine ⟨0, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with k hk
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λ hΛ Rs _
  refine ⟨1, one_pos, fun M _ _ => ?_⟩
  have h0 : 0 < Λ := by linarith
  calc Λ ^ (-k) * Λ ^ 2 = Λ ^ (-k + 2) := by rw [Real.rpow_add h0, Real.rpow_ofNat]
    _ ≤ Λ ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ (by linarith)
    _ = 1 := Real.rpow_zero Λ

end Lower

open Lower in
/-- **Proposition 17.1, Lower junction** (`p.junc.lower`, line 6897). -/
theorem lowerJunction : Phi44Eps.LowerJunction.Stmt := by
  intro K
  filter_upwards [exists_inputs K] with c₁ ⟨hc, hc1, C, hC, hI⟩ C₀
  obtain ⟨A, hstep⟩ := claim_step C hC c₁ hc hc1 (max C₀ 1) (le_max_right _ _)
  refine (hI.and ((forJunctionSettings_large K (max A 1)).and (forJunctionSettings_slope K))).mono ?_
  rintro J M Rmax ⟨I, ⟨l1, l2, l3, l4, l5, l6⟩, l7⟩ T R κ hR hRT hT H h b x₀ s hb hs hsR
  have hA := le_max_left A 1
  have H' : M.LowerJunctionHyp J (max C₀ 1) T R κ := by
    have h0 : 0 ≤ R := by linarith [I.adm.s₀_pos]
    exact ⟨H.rate_pos, H.le_length, H.length_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0),
      fun s hs => (H.invMob_le s hs).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _), H.cost_le⟩
  have cx : Ctx c₁ (max C₀ 1) A C J M Rmax T R κ b :=
    ⟨I, hC, hc, hc1, le_max_right _ _, hR, hRT, hT, H', hb, hA.trans l1, l3, (mul_le_mul_of_nonneg_right hA l3.le).trans l4, l5, (mul_le_mul_of_nonneg_right hA l5.le).trans l6, by nlinarith, l7⟩
  have key := claim_all (h := h) (x₀ := x₀) (fun s hs hsR => hstep Rmax T R κ s J M h b x₀ cx hs hsR) I.adm.s₀_pos s hs hsR
  refine (le_of_eq (lintegral_congr fun k => ?_)).trans (key.trans_eq ?_)
  · have hς : 1 ≤ M.size s x₀ k := one_le_obsSize (by linarith [I.adm.s₀_pos]) _ _
    rw [Real.rpow_neg (by linarith)]
  · rw [logScale, bSq, envAt, sbar, mul_div_assoc]

end Phi44Eps.Proofs
