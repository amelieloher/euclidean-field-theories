module

public import SigmaModel.Statements.Prob.Calculus
import SigmaModel.Proofs.Count.TransferCover.ProductDifference
import Mathlib.Tactic.Positivity

/-!
# Lipschitz bound for the logarithmic partition polynomial

`ProbLogJetLipschitz`, P2:L2297–2299.
The finite-product difference estimate of L7028 gives a bound for each
partition term, and the sum over label subsets makes the constant uniform.
-/

public section

open Finset

namespace SigmaModel

theorem ProbLogJetLipschitz.proof : ProbLogJetLipschitz.Stmt := by
  intro m B hB
  let D := max 1 B
  let weight {s : Finset (Fin m)} (P : Finpartition s) : ℝ :=
    |(-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ)| *
      (P.parts.card : ℝ) * D ^ P.parts.card
  let cost (s : Finset (Fin m)) := ∑ P : Finpartition s, weight P
  have hD : 1 ≤ D := le_max_left _ _
  have hBD : B ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hweight {s : Finset (Fin m)} (P : Finpartition s) : 0 ≤ weight P := by
    unfold weight
    positivity
  have hcost (s : Finset (Fin m)) : 0 ≤ cost s := sum_nonneg fun P _ => hweight P
  refine ⟨∑ s : Finset (Fin m), cost s, sum_nonneg (fun s _ => hcost s), ?_⟩
  intro s z z' δ hδ h
  unfold probLogJet
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ P : Finpartition s, weight P * δ := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun P _ => ?_)
      rw [← mul_sub, abs_mul]
      have hp := norm_prod_sub_le_card P.parts z z' D δ hD hδ
        (fun t ht => (by simpa only [Real.norm_eq_abs] using (h t (P.le ht)).1.trans hBD))
        (fun t ht => (by simpa only [Real.norm_eq_abs] using (h t (P.le ht)).2.1.trans hBD))
        (fun t ht => (by simpa only [Real.norm_eq_abs] using (h t (P.le ht)).2.2))
      rw [Real.norm_eq_abs] at hp
      unfold weight
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ = cost s * δ := by
      change _ = (∑ P : Finpartition s, weight P) * δ
      rw [sum_mul]
    _ ≤ (∑ t : Finset (Fin m), cost t) * δ :=
      mul_le_mul_of_nonneg_right (single_le_sum (fun t _ => hcost t) (mem_univ s)) hδ

end SigmaModel
