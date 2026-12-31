module

import KPZ.Proofs.Sec09a.ForecastOne.Lattice
public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sanity
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Lattice lists for the centred local tests

Coordinate rounding and the list cardinalities for
Step 1 of the proof of Lemma 9.13.
-/

public section

namespace KPZ.LongFlat

/-- The integer coordinate box of radius `m`. -/
def latticeBox (m : ℤ) : Finset (Fin 2 → ℤ) :=
  ((Finset.Icc (-m) m).product (Finset.Icc (-m) m)).map
    ⟨fun p : ℤ × ℤ => ![p.1, p.2], fun a b h => by
      apply Prod.ext
      · simpa only [Matrix.cons_val_zero] using congrFun h 0
      · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using congrFun h 1⟩

theorem mem_latticeBox {m : ℤ} {z : Fin 2 → ℤ} :
    z ∈ latticeBox m ↔ ∀ i, |z i| ≤ m := by
  constructor
  · intro hz i
    obtain ⟨⟨a, b⟩, hmem, rfl⟩ := Finset.mem_map.1 hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hmem
    fin_cases i
    · exact abs_le.2 (Finset.mem_Icc.1 ha)
    · exact abs_le.2 (Finset.mem_Icc.1 hb)
  · intro hz
    have hab : (z 0, z 1) ∈ (Finset.Icc (-m) m).product (Finset.Icc (-m) m) :=
      Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 (hz 0)), Finset.mem_Icc.2 (abs_le.1 (hz 1))⟩
    refine Finset.mem_map.2 ⟨(z 0, z 1), hab, ?_⟩
    funext i
    fin_cases i <;> rfl

theorem latticeBoxCard {m : ℤ} (hm : 0 ≤ m) :
    ((latticeBox m).card : ℝ) = (2 * m + 1) ^ 2 := by
  have hcard : ((Finset.Icc (-m) m).card : ℤ) = m + 1 - (-m) :=
    Int.card_Icc_of_le (-m) m (by omega)
  simp only [latticeBox, Finset.card_map]
  rw [show (Finset.Icc (-m) m).product (Finset.Icc (-m) m) =
    (Finset.Icc (-m) m) ×ˢ (Finset.Icc (-m) m) by rfl, Finset.card_product, Nat.cast_mul]
  have hcardR : ((Finset.Icc (-m) m).card : ℝ) = (m : ℝ) + 1 - (-(m : ℝ)) := by
    exact_mod_cast hcard
  rw [hcardR]
  ring

/-- Every planar vector with coordinates in the box rounds to a point within distance one. -/
theorem exists_latticeMatch {x : Plane} {R : ℝ} (hx : ∀ i, |x i| ≤ R) :
    ∃ z ∈ latticeBox ⌊R + 1 / 2⌋, ‖x - latticePoint z‖ ≤ 1 := by
  let z : Fin 2 → ℤ := fun i => round (x i)
  have he (i : Fin 2) : |x i - (z i : ℝ)| ≤ 1 / 2 := abs_sub_round (x i)
  refine ⟨z, mem_latticeBox.2 ?_, ?_⟩
  · intro i
    apply Int.le_floor.2
    rw [Int.cast_abs]
    have h := abs_add_le (x i) ((z i : ℝ) - x i)
    rw [show x i + ((z i : ℝ) - x i) = z i by ring, abs_sub_comm] at h
    linarith only [h, hx i, he i]
  · have hcoord (i : Fin 2) : |(x - latticePoint z) i| ≤ 1 / 2 := he i
    have hsq (i : Fin 2) : ((x - latticePoint z) i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    have hnorm := EuclideanSpace.real_norm_sq_eq (x - latticePoint z)
    rw [Fin.sum_univ_two] at hnorm
    nlinarith only [hnorm, hsq 0, hsq 1, norm_nonneg (x - latticePoint z)]

end KPZ.LongFlat
