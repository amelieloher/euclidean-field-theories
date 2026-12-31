module

public import Phi44.Proofs.S7.Capacity.Slab
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Mathlib.Tactic.Linarith

/-!
# Rectangular Neumann estimate in nonnegative coordinates

Paper line 1147. Cast each cell to its integer lattice box and
use the Neumann estimate for the restriction there.
-/

open Finset

namespace Phi44.Proofs

private def capacityNatEmbed : (Fin 4 → ℕ) ↪ Site where
  toFun p j := p j
  inj' := by
    intro p q hh
    funext j
    have h := congrFun hh j
    change (p j : ℤ) = (q j : ℤ) at h
    exact_mod_cast h

private theorem capacity_rect_map (lo hi : Fin 4 → ℕ) (hlt : ∀ j, lo j < hi j) :
    (capacityRectangle lo hi).map capacityNatEmbed =
      siteBox (capacityNatEmbed lo) (fun j => hi j - lo j) := by
  ext p
  simp only [mem_map, siteBox, Fintype.mem_piFinset, mem_Ico, capacity_mem_rectangle]
  have hsize (j : Fin 4) :
      capacityNatEmbed lo j + (hi j - lo j : ℕ) = (hi j : ℤ) := by
    change (lo j : ℤ) + (↑(hi j - lo j) : ℤ) = _
    rw [Int.ofNat_sub (hlt j).le]
    omega
  constructor
  · rintro ⟨q, hq, rfl⟩ j
    rw [hsize]
    change (lo j : ℤ) ≤ (q j : ℤ) ∧ (q j : ℤ) < (hi j : ℤ)
    exact ⟨by exact_mod_cast (hq j).1, by exact_mod_cast (hq j).2⟩
  · intro hp
    let q (j : Fin 4) := (p j).toNat
    have hz (j : Fin 4) : (0 : ℤ) ≤ p j := (Int.natCast_nonneg _).trans (hp j).1
    have hq : capacityNatEmbed q = p := funext fun j => Int.toNat_of_nonneg (hz j)
    refine ⟨q, fun j => ?_, hq⟩
    have hh := hp j
    rw [hsize, ← hq] at hh
    change (lo j : ℤ) ≤ (q j : ℤ) ∧ (q j : ℤ) < (hi j : ℤ) at hh
    exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩

private theorem capacity_rect_add (p : Fin 4 → ℕ) (k : Fin 4) :
    capacityNatEmbed p + unitVec k = capacityNatEmbed (p + Pi.single k 1) := by
  funext j
  change (p j : ℤ) + unitVec k j = ((p j + (Pi.single k 1 : Fin 4 → ℕ) j : ℕ) : ℤ)
  rw [Int.natCast_add]
  congr 1
  by_cases hj : j = k
  · subst j; simp [unitVec]
  · simp [unitVec, Pi.single_eq_of_ne hj]

/-- Pull the Neumann bound back to natural-coordinate rectangles.
Adding boundary terms on the right is harmless. -/
public theorem capacity_rectangle_poincare_of (hP : NeumannPoincare.box.Stmt)
    {lo hi : Fin 4 → ℕ} (hlt : ∀ j, lo j < hi j) (R : ℕ) (hR : ∀ j, hi j - lo j ≤ 2 * R)
    (Z : (Fin 4 → ℕ) → ℝ) :
    ∑ p ∈ capacityRectangle lo hi,
      (Z p - (∑ y ∈ capacityRectangle lo hi, Z y) / (capacityRectangle lo hi).card) ^ 2 ≤
        2 * (R : ℝ) ^ 2 * ∑ p ∈ capacityRectangle lo hi, ∑ k, (Z (p + Pi.single k 1) - Z p) ^ 2 := by
  let f (z : Site) := Z (fun j => (z j).toNat)
  have he (p : Fin 4 → ℕ) : f (capacityNatEmbed p) = Z p := by
    change Z (fun j => ((p j : ℕ) : ℤ).toNat) = Z p
    simp only [Int.toNat_natCast]
  have hp := hP (capacityNatEmbed lo) (fun j => hi j - lo j) (2 * R) f
    (fun j => Nat.sub_pos_of_lt (hlt j)) hR
  rw [← capacity_rect_map lo hi hlt] at hp
  simp only [card_map, sum_map, he] at hp
  rw [div_eq_inv_mul]
  refine hp.trans ?_
  unfold boxEnergy
  simp only [sum_map, capacity_rect_add, he, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (2 * (R : ℝ)) ^ 2 / 2 = 2 * (R : ℝ) ^ 2 by ring]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => sum_le_sum fun k _ => ?_) (by positivity)
  split <;> first | exact le_rfl | exact sq_nonneg _

end Phi44.Proofs
