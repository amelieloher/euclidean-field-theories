module

public import SigmaModel.Proofs.Drift.MapFolding.WickProducts

/-!
# Period-independent Wick shape indices for the expectations

L2435. The pairing and the assignment of outer labels depend only
on the arity. The fine-slot mask is included as a zero-one factor.
-/

public section

open Finset MeasureTheory
open SigmaModel.Bg

namespace SigmaModel.DriftMapFold

abbrev MomentShape (n m : ℕ) :=
  (U : (Finset.univ : Finset (Fin n)).powerset) ×
    {π : Finpartition U.val // IsPairing π} × (Fin m ↪ ↥(Finset.univ \ U.val))

open Classical in
theorem moment_shape_sum {n m : ℕ} {κ E : Type*} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (N : Finset (Fin n))
    (a : Fin n → κ) (L : Fin n → E →L[ℝ] ℝ) (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v =>
      ∫ z, ∏ j : Fin n, ((if j ∈ N then z (a j) else 0) + L j v) ∂gaussianCoords 0 S) 0 w =
      ∑ s : MomentShape n m, if s.1.val ⊆ N ∧ (univ \ s.1.val).card = m then
        (∏ b : s.2.1.val.parts,
          S (a (pairingLeft s.2.1.val b)) (a (pairingRight s.2.1.val b))) *
          ∏ i, L (s.2.2 i).val (w i)
      else 0 := by
  classical
  rw [masked_moment_edge_products S hS univ N (subset_univ _) a L m w]
  have he :
      (N.powerset.filter (fun U => (univ \ U).card = m)) =
        ((univ : Finset (Fin n)).powerset.filter
          (fun U => U ⊆ N ∧ (univ \ U).card = m)) := by
    ext U
    simp
  rw [he, sum_filter, ← sum_coe_sort, Fintype.sum_sigma]
  refine sum_congr rfl fun U _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases h : U.val ⊆ N ∧ (univ \ U.val).card = m
  · rw [ite_eq_left h]
    simp only [h]
    rw [← sum_filter]
    simp only [and_self, ite_true]
    exact sum_subtype _ (fun π => by simp) _
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro π _
    exact sum_eq_zero fun e _ => ite_eq_right h

end SigmaModel.DriftMapFold

