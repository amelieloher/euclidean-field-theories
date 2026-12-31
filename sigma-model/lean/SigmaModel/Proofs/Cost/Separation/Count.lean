module

public import SigmaModel.Proofs.Cost.Separation.Partition
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Cost level counts

`CostLevelCount` bounds pair counts in L4869–L4873, L4911, and L6034.


-/

public section

namespace SigmaModel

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

private theorem pairCardLEOfDist {t w : ℕ} (E X : Finset (Site t w))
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

private theorem costCellCardLE {t w : ℕ} (a z : Site t w) (s : ℕ) :
    (costCell a s z).card ≤ s * s := by
  unfold costCell square
  exact Finset.card_image_le.trans (by simp)

theorem CostLevelCount.proof : CostLevelCount.Stmt := by
  classical
  intro L hL
  have hpos (i : ℕ) : 0 < L ^ i := Nat.pow_pos (by omega)
  refine ⟨625 * L ^ 2, by have := hpos 2; omega, ?_⟩
  intro t w S k hS hdvd ht hw a X E hE
  have partition := (CostLevelPartition.proof L t w S k hL hS hdvd ht hw a).2
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hdist x (hx : x ∈ E) y (hy : y ∈ X) (hlevel : costLevel a L k x y = some i) :=
      ((partition x (hE hx) y hy).2 i hlevel).2.2.1 hi
    refine (pairCardLEOfDist E X _ (12 * L ^ (i + 1)) hdist).trans ?_
    have hside : (2 * (12 * L ^ (i + 1)) + 1) ^ 2 ≤ (25 * L ^ (i + 1)) ^ 2 := by
      have := hpos (i + 1)
      exact Nat.pow_le_pow_left (by omega) 2
    calc
      _ ≤ (25 * L ^ (i + 1)) ^ 2 * E.card := Nat.mul_le_mul_right _ hside
      _ = _ := by ring
  · intro x _ y _
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product]
    refine (Nat.mul_le_mul (costCellCardLE a x (L ^ k)) (costCellCardLE a y (L ^ k))).trans_eq ?_
    ring
  · refine pairCardLEOfDist E X _ 9 ?_
    intro x hx y hy hlevel
    exact Nat.lt_succ_iff.mp ((partition x (hE hx) y hy).1.mp hlevel)

end SigmaModel
