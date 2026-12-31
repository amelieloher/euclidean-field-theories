module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S7.Convex.Envelope

/-!
# Entrywise bounds from weighted rows

The contribution of the transported Hessian remainder in paper line
2053 is estimated in the weighted row norm. This supplies the
entrywise bound at the rate required for the fit in line 2057.
-/

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- A weighted row bound controls each entry at the same rate. -/
public theorem stepA_entry_le_of_weightedRow {r ε : ℝ} (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hF : ∀ x, ∑ y, Real.exp (r * torusDist x y) * |F x y| ≤ ε) (x y : TorusSite N) :
    |F x y| ≤ ε * env r 1 ![x, y] := by
  have hs : Real.exp (r * torusDist x y) * |F x y| ≤ ε :=
    (Finset.single_le_sum (f := fun z => Real.exp (r * torusDist x z) * |F x z|)
      (fun z _ => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) (Finset.mem_univ y)).trans (hF x)
  have he : Real.exp (-r * torusDist x y) ≤ env r 1 ![x, y] := by
    unfold env
    simp only [Pi.one_apply, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hxx : torusDist x x = 0 := by simp [torusDist, cdist]
    have h := Finset.single_le_sum
      (f := fun z => Real.exp (-r * (torusDist z x + torusDist z y)))
      (fun z _ => Real.exp_nonneg _) (Finset.mem_univ x)
    simpa only [hxx, zero_add] using h
  have hε : 0 ≤ ε := (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)).trans hs
  calc
    _ ≤ ε * Real.exp (-r * torusDist x y) := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hs)
    _ ≤ _ := mul_le_mul_of_nonneg_left he hε

end Phi44.Proofs
