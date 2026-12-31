module

public import SigmaModel.Defs.Spins
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.ValMinAbs

/-! Two empty intervals among the projected sites for `TiltCumulantDiameter`, P2:L5247. -/

public section

namespace SigmaModel.TiltCumulantDiameter

open Finset

/-- A list of `p` coordinates misses a whole bucket among `p+1` disjoint buckets. -/
theorem exists_empty_interval {p g : ℕ} (v : Fin p → ℕ) (start : ℕ) (hg : 0 < g) :
    ∃ a, start ≤ a ∧ a + g ≤ start + (p + 1) * g ∧
      ∀ i, v i < a ∨ a + g ≤ v i := by
  classical
  let occupied := univ.image fun i => (v i - start) / g
  obtain ⟨k, hk, hm⟩ := exists_mem_notMem_of_card_lt_card
    (s := occupied) (t := range (p + 1)) (by
      have h := card_image_le (s := (univ : Finset (Fin p)))
        (f := fun i => (v i - start) / g)
      simpa [occupied] using Nat.lt_succ_of_le (by simpa using h))
  rw [mem_range] at hk
  refine ⟨start + k * g, Nat.le_add_right _ _, ?_, ?_⟩
  · rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · intro i
    by_contra! hi
    apply hm
    apply mem_image.mpr
    refine ⟨i, mem_univ _, le_antisymm ?_ ?_⟩
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hg, Nat.succ_mul]
      omega
    · rw [Nat.le_div_iff_mul_le hg]
      omega

/-- Both directed arcs between two cyclic coordinates are at least their cyclic distance. -/
theorem cyclicDist_le_val_and_complement {m : ℕ} [NeZero m] (z : ZMod m) :
    z.valMinAbs.natAbs ≤ z.val ∧ z.valMinAbs.natAbs ≤ m - z.val := by
  rw [ZMod.valMinAbs_def_pos]
  have hv := z.val_lt
  split_ifs with h <;> omega

/-- Realize the real diameter in the conclusion as one of the integer distances. -/
theorem exists_diameter_pair {m p : ℕ} [Nonempty (Fin p)] (x : Fin p → Site m m) :
    ∃ i k : Fin p, (∀ a b, siteDist (x a) (x b) ≤ siteDist (x i) (x k)) ∧
      (⨆ a : Fin p, ⨆ b : Fin p, (siteDist (x a) (x b) : ℝ)) = siteDist (x i) (x k) := by
  obtain ⟨ik, _, hik⟩ := exists_max_image (univ : Finset (Fin p × Fin p))
    (fun ab => siteDist (x ab.1) (x ab.2)) univ_nonempty
  have h (a b : Fin p) := hik (a, b) (mem_univ _)
  refine ⟨ik.1, ik.2, h, le_antisymm ?_ ?_⟩
  · exact ciSup_le fun a => ciSup_le fun b => by exact_mod_cast h a b
  · exact (le_ciSup (Finite.bddAbove_range fun b => (siteDist (x ik.1) (x b) : ℝ))
      ik.2).trans (le_ciSup (Finite.bddAbove_range (fun a : Fin p =>
        ⨆ b : Fin p, (siteDist (x a) (x b) : ℝ))) ik.1)

end SigmaModel.TiltCumulantDiameter
