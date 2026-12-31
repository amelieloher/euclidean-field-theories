module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Grad.ProjectionVariance.Basic

/-!
# GradAllOmissionGradients (t.grad.project, P2:L3723–3725)

The empty omission can be included in each site supremum: its law is the compact law,
and there metric equivalence bounds the site derivatives by the dual gradient.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist

namespace SigmaModel

open GradProjectionVariance in
/-- P2:L3723–3725. -/
theorem GradAllOmissionGradients.proof : GradAllOmissionGradients.Stmt := by
  intro R n _ _ t b K B hB hg U _ W hW f _ hint
  set μ := compactLaw t b U with hμ
  have hae := ae_compactLaw hg b U
  have hdual : Integrable (complexDualSq K W f) μ := hint.1
  have hsite (x : Site R R) : Integrable (fun q => complexSiteSq f q x) μ := by
    rw [hμ, ← omittedLaw_empty hg]
    exact hint.2 x ∅
  have hD0 : 0 ≤ ∫ q, complexDualSq K W f q ∂μ := by
    refine integral_nonneg_of_ae (hae.mono fun q hq => ?_)
    exact (sum_complexSiteSq_le_dual hB.le hW f hq.1).1
  have hsum : ∑ x, ∫ q, complexSiteSq f q x ∂μ ≤ B * ∫ q, complexDualSq K W f q ∂μ := by
    rw [← integral_finsetSum _ fun x _ => hsite x, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun x _ => hsite x)
      (hdual.const_mul B) (hae.mono fun q hq => ?_)
    exact (sum_complexSiteSq_le_dual hB.le hW f hq.1).2
  have hbdd (x : Site R R) : BddAbove {s | ∃ D : Finset (Site R R), D.Nonempty ∧
      s = ∫ q, complexSiteSq f q x ∂omittedLaw t b U D} := by
    refine (Set.finite_range fun D : Finset (Site R R) =>
      ∫ q, complexSiteSq f q x ∂omittedLaw t b U D).bddAbove.mono ?_
    rintro _ ⟨D, -, rfl⟩
    exact ⟨D, rfl⟩
  have hsup0 (x : Site R R) : 0 ≤ sSup {s | ∃ D : Finset (Site R R), D.Nonempty ∧
      s = ∫ q, complexSiteSq f q x ∂omittedLaw t b U D} := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨D, -, rfl⟩
    exact integral_nonneg fun q => siteSq_nonneg f q x
  have hO0 : 0 ≤ omittedGradient t b U f := Finset.sum_nonneg fun x _ => hsup0 x
  have hx (x : Site R R) :
      sSup (Set.range (fun D : Finset (Site R R) =>
        ∫ q, complexSiteSq f q x ∂omittedLaw t b U D)) ≤
      (∫ q, complexSiteSq f q x ∂μ) + sSup {s | ∃ D : Finset (Site R R), D.Nonempty ∧
        s = ∫ q, complexSiteSq f q x ∂omittedLaw t b U D} := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨D, rfl⟩
    dsimp only
    rcases D.eq_empty_or_nonempty with rfl | hD
    · rw [omittedLaw_empty hg]
      exact le_add_of_nonneg_right (hsup0 x)
    · refine le_add_of_nonneg_of_le (integral_nonneg fun q => siteSq_nonneg f q x) ?_
      exact le_csSup (hbdd x) ⟨D, hD, rfl⟩
  refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
  rw [Finset.sum_add_distrib]
  change _ + omittedGradient t b U f ≤ (B + 1) * gradientCost t b K U W f
  unfold gradientCost
  rw [← hμ]
  nlinarith [mul_nonneg hB.le hO0]

end SigmaModel

end
