module

public import SigmaModel.Defs.Spins
import SigmaModel.Proofs.Ends.ChordSearch.TorusExpSum
import Mathlib.Algebra.Order.Field.GeomSum

/-! Exponential row and interval sums for GapPieceInteraction, P2:L5853. -/

public section

namespace SigmaModel.GapPieceInteraction

open CompactBondWeightSum (sum_exp_siteDist_le)

/-- A cyclic lattice sum with a lower bound by one of two distances in every term. -/
theorem exp_row_le_of_dist_or {w : ℕ} [NeZero w] {a c : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hac : 2*a ≤ c) (x : Site w w) (T : Finset (Site w w)) (d e : ℕ)
    (h : ∀ y ∈ T, d ≤ siteDist x y ∨ e ≤ siteDist x y) :
    ∑ y ∈ T, Real.exp (-c * siteDist x y) ≤
      (Real.exp (-a*d) + Real.exp (-a*e)) * (4/a)^2 := by
  have hsplit (y : Site w w) :
      Real.exp (-c * siteDist x y) ≤ Real.exp (-a * siteDist x y) *
        Real.exp (-a * siteDist x y) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hac
      (show (0 : ℝ) ≤ (siteDist x y : ℝ) by positivity)
    linarith
  have hmono {l r : ℕ} (hlr : l ≤ r) : Real.exp (-a*r) ≤ Real.exp (-a*l) := by
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by exact_mod_cast hlr) (by linarith))
  calc
    _ ≤ ∑ y ∈ T, (Real.exp (-a*d) + Real.exp (-a*e)) *
          Real.exp (-a * siteDist x y) := by
      apply Finset.sum_le_sum
      intro y hy
      refine (hsplit y).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      rcases h y hy with hdy | hey
      · exact (hmono hdy).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · exact (hmono hey).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun _ _ _ => (Real.exp_pos _).le)).trans (sum_exp_siteDist_le ha ha₁ x)

/-- Exponential weights of the depth in a finite integer interval have a uniform sum. -/
theorem sum_exp_depth_le {a : ℝ} (ha : 0 < a) (h : ℕ) :
    ∑ j ∈ Finset.range h, Real.exp (-a * (min j (h-1-j) : ℕ)) ≤
      2 / (1 - Real.exp (-a)) := by
  let f (j : ℕ) := Real.exp (-a*j)
  have hf : ∑ j ∈ Finset.range h, f j ≤ 1 / (1 - Real.exp (-a)) := by
    have he : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simpa [f, ← Real.exp_nat_mul, mul_comm, ← Finset.range_eq_Ico] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := h) (Real.exp_pos (-a)).le he)
  calc
    _ ≤ ∑ j ∈ Finset.range h, (f j + f (h-1-j)) := by
      apply Finset.sum_le_sum
      intro j _
      rcases le_total j (h-1-j) with hj | hj
      · rw [min_eq_left hj]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [min_eq_right hj]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ = 2 * ∑ j ∈ Finset.range h, f j := by
      rw [Finset.sum_add_distrib, Finset.sum_range_reflect, two_mul]
    _ ≤ _ := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hf (by norm_num)

end SigmaModel.GapPieceInteraction
