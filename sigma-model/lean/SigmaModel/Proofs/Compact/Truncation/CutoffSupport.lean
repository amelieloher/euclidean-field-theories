module

public import SigmaModel.Statements.Compact.Tests

/-!
# CompactCutoffSupport (P2:L905, L1477)
The product support bound and the selecting-bond implication.

-/

public section

open SigmaModel.Compact

namespace SigmaModel

theorem CompactCutoffSupport.proof : CompactCutoffSupport.Stmt := by
  intro d hd n R _ _ _ q hq
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  have hR' : Nonempty (Site R R) := ⟨0⟩
  constructor
  · intro hne
    have h1 : ∀ x, weightedEnergy d.rate q x < 3 * d.T := by
      intro x
      have hx := Finset.prod_ne_zero_iff.mp hne x (Finset.mem_univ x)
      have : d.Ezero q x / d.T < 2 := by
        by_contra hc
        exact hx (d.cut.zero _ (not_lt.mp hc))
      rw [div_lt_iff₀ hT] at this
      have := (hq x).2
      linarith
    obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := weightedEnergy d.rate q)
    unfold Ecut
    rw [← hx]; exact h1 x
  · intro x hx
    by_contra hc
    push Not at hc
    have h0 : d.Ezero q x = 0 := by
      unfold Tests.Ezero
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · rw [d.chordCut.one _ (hc e he)]; ring
      · rfl
    unfold Tests.χ at hx
    rw [h0, zero_div, d.cut.one 0 (by norm_num)] at hx
    exact lt_irrefl _ hx

end SigmaModel
