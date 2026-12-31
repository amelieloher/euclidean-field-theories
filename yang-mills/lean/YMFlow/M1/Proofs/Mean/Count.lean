module
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Tactic.Group
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Resolvent.Resolvent01

/-!
# Mean: counting

The cubes: `|𝒴| R⁴ ≤ L⁴`; the points, links and plaquettes inside `Y₀`: at most `R⁴`, `4R⁴`, `6R⁴`; the cubes are disjoint.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Mean

open YMFlow

variable {L : ℕ+}

/-- `|𝒴| R⁴ ≤ L⁴`. -/
theorem cube_count_le (R : ℕ) :
    (Fintype.card (CubeIdx (L : ℕ) R) : ℝ) * (R : ℝ) ^ 4 ≤ ((L : ℕ) : ℝ) ^ 4 := by
  rw [Lib.Graphs.card_cubeIdx]
  push_cast
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Lib.Resolvent.cubeCount_mul_le (L := L) R) 4

open Classical in
theorem card_Y0_le (R : ℕ) :
    (Finset.univ.filter fun x : Pt (Torus L) => InY0 R x).card ≤ R ^ 4 := by
  have h : (Finset.univ.filter fun x : Pt (Torus L) => InY0 R x).card ≤
      (Fintype.piFinset fun _ : Dir => Finset.range R).card := by
    refine Finset.card_le_card_of_injOn (fun x γ => (x γ).val) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      exact hx
    · intro x _ y _ hxy
      funext γ
      exact ZMod.val_injective _ (congrFun hxy γ)
  simpa using h

open Classical in
theorem card_links_Y0_le (R : ℕ) :
    (Finset.univ.filter fun e : Link (Torus L) => InternalY0 R e).card ≤ 4 * R ^ 4 := by
  have h : (Finset.univ.filter fun e : Link (Torus L) => InternalY0 R e) ⊆
      (Finset.univ.filter fun x : Pt (Torus L) => InY0 R x) ×ˢ (Finset.univ : Finset Dir) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact he.1
  have := (Finset.card_le_card h).trans_eq (Finset.card_product _ _)
  have h4 : (Finset.univ : Finset Dir).card = 4 := by simp
  rw [h4] at this
  have := Nat.mul_le_mul_right 4 (card_Y0_le (L := L) R)
  omega

open Classical in
theorem card_plaq_Y0_le (R : ℕ) :
    (Finset.univ.filter fun p : Plaq (Torus L) => ∀ k, InternalY0 R (p.links k)).card ≤ 6 * R ^ 4 := by
  have h : (Finset.univ.filter fun p : Plaq (Torus L) => ∀ k, InternalY0 R (p.links k)) ⊆
      (Finset.univ.filter fun x : Pt (Torus L) => InY0 R x) ×ˢ
        (Finset.univ : Finset {ij : Dir × Dir // ij.1 < ij.2}) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact (hp 0).1
  have := (Finset.card_le_card h).trans_eq (Finset.card_product _ _)
  have h6 : (Finset.univ : Finset {ij : Dir × Dir // ij.1 < ij.2}).card = 6 := by
    simp only [Finset.card_univ]
    decide
  rw [h6] at this
  have := Nat.mul_le_mul_right 6 (card_Y0_le (L := L) R)
  omega

end YMFlow.M1.Mean
