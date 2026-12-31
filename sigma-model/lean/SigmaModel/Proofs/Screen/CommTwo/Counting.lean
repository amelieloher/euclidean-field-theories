module

public import SigmaModel.Defs.Cost.Cells
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-! Site-pair ball counts for L6034–L6041.
Adapted from sigma-model, Proofs/Cost/Separation/Count.lean. -/

public section

namespace SigmaModel.ScreenCommTwo

/-- Centered coordinate differences inject a finite ball into an integer square. -/
private theorem filteredBallCardLE {t w : ℕ} (F : Finset (Site t w)) (x : Site t w) (r : ℕ) :
    (F.filter fun y => siteMaxDist x y ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  have h : (F.filter fun y => siteMaxDist x y ≤ r).card ≤
      (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).card := by
    refine Finset.card_le_card_of_injOn
      (fun y => ((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs)) ?_ ?_
    · intro y hy
      have hdist := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      unfold siteMaxDist at hdist
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
      omega
    · intro y _ z _ e
      have e₁ := ZMod.injective_valMinAbs (congrArg Prod.fst e)
      have e₂ := ZMod.injective_valMinAbs (congrArg Prod.snd e)
      exact Prod.ext (sub_right_injective e₁) (sub_right_injective e₂)
  refine h.trans_eq ?_
  rw [Finset.card_product, Int.card_Icc]
  have hside : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [hside, pow_two]

theorem pairCardLEOfDist {t w : ℕ} (E X : Finset (Site t w))
    (p : Site t w × Site t w → Prop) [DecidablePred p] (r : ℕ)
    (hdist : ∀ x ∈ E, ∀ y ∈ X, p (x, y) → siteMaxDist x y ≤ r) :
    ((E ×ˢ X).filter p).card ≤ (2 * r + 1) ^ 2 * E.card := by
  have hcount : ((E ×ˢ X).filter p).card = ∑ x ∈ E, (X.filter fun y => p (x, y)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [hcount, mul_comm]
  refine (Finset.sum_le_card_nsmul E _ ((2 * r + 1) ^ 2) ?_).trans_eq (by simp)
  intro x hx
  refine (Finset.card_le_card ?_).trans (filteredBallCardLE X x r)
  intro y hy
  obtain ⟨hyX, hyp⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hyX, hdist x hx y hyX hyp⟩

end SigmaModel.ScreenCommTwo
