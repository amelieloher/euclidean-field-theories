module

public import SigmaModel.Statements.Exp.Terms
import Mathlib.Data.Nat.Choose.Sum

/-!
# MatrixTerms: grouping the walks (L1604–L1614, L1630–L1634)

The coefficient obtained by restriction to subsets of a set of blocks keeps precisely
the walks whose visited blocks equal that set.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open Classical

theorem visitedCoefficient {B : Type*} (P Q : Finset B) :
    (∑ R ∈ P.powerset, if Q ⊆ R then (-1 : ℝ) ^ (P \ R).card else 0) =
      if Q = P then 1 else 0 := by
  classical
  by_cases h : Q ⊆ P
  · rw [← Finset.sum_filter]
    calc
      _ = ∑ D ∈ (P \ Q).powerset, (-1 : ℝ) ^ D.card := by
        refine Finset.sum_nbij' (fun R => P \ R) (fun D => P \ D) ?_ ?_ ?_ ?_ ?_
        · intro R hR
          simp only [Finset.mem_filter, Finset.mem_powerset] at hR ⊢
          exact Finset.sdiff_subset_sdiff le_rfl hR.2
        · intro D hD
          simp only [Finset.mem_filter, Finset.mem_powerset] at hD ⊢
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨h hx, fun hxD => (Finset.mem_sdiff.mp (hD hxD)).2 hx⟩
        · intro R hR
          exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1)
        · intro D hD
          exact Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hD).trans Finset.sdiff_subset)
        · intro _ _
          rfl
      _ = if P \ Q = ∅ then 1 else 0 := by
        have hc := congrArg (fun z : ℤ => (z : ℝ))
          (Finset.sum_powerset_neg_one_pow_card (x := P \ Q))
        simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_zero,
          Int.cast_ite] using hc
      _ = _ := by
        rw [if_congr (show P \ Q = ∅ ↔ Q = P from
          ⟨fun hD => h.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hD),
            fun hQ => by rw [hQ, Finset.sdiff_self]⟩)] <;> rfl
  · rw [ite_eq_right (fun hQ => h (hQ.le))]
    apply Finset.sum_eq_zero
    intro R hR
    exact ite_eq_right (fun hQR => h (hQR.trans (Finset.mem_powerset.mp hR)))

/-- Möbius inversion on a finite family of walks. -/
theorem regroupFinite {B W : Type*} (P : Finset B) (S : Finset W)
    (visited : W → Finset B) (weight : W → ℝ) :
    (∑ R ∈ P.powerset, (-1 : ℝ) ^ (P \ R).card *
      ∑ w ∈ S, if visited w ⊆ R then weight w else 0) =
      ∑ w ∈ S, if visited w = P then weight w else 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = (∑ R ∈ P.powerset, if visited w ⊆ R then (-1 : ℝ) ^ (P \ R).card else 0)
        * weight w := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro R _
      split <;> simp_all
    _ = _ := by rw [visitedCoefficient]; split <;> simp_all

end SigmaModel.ExpMatrixTerms

