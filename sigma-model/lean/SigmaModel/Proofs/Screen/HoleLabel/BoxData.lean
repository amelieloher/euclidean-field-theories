module

public import SigmaModel.Statements.Screen.Hole
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The score data used by ScreenHoleLabelEnergy

L5869 and L5827–L5847. The conditional weight is constant off its prescribed
spin labels, and the nearest-neighbour coefficients give the degree bounds.
-/

public section

open MeasureTheory
open scoped ENat

namespace SigmaModel.ScreenHoleLabelEnergy

open FormCalc Bg

variable {n t w : ℕ}

private theorem sum_indicator_site (X : Finset (Site t w)) (z : Site t w) :
    (∑ y : X, if (y : Site t w) = z then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases hz : z ∈ X
  · have h (y : X) : (y : Site t w) = z ↔ y = ⟨z, hz⟩ :=
      ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    simp [h]
  · have h (y : X) : (y : Site t w) ≠ z := fun e => hz (e ▸ y.property)
    simp [h]

theorem bond_row (X : Finset (Site t w)) (x : X) :
    ∑ y : X, bondCount (Subtype.val : X → Site t w) x y ≤ 4 := by
  classical
  unfold bondCount
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun i _ => ?_).trans_eq (by norm_num)
  rw [Finset.sum_add_distrib]
  have hp := sum_indicator_site X (x.val + step t w i)
  have hm := sum_indicator_site X (x.val - step t w i)
  simp_rw [eq_comm (a := x.val), ← eq_sub_iff_add_eq]
  linarith

theorem exterior_norm (X : Finset (Site t w)) (η : Config (Site t w) n) (x : X) :
    ‖exteriorField X η x‖ ≤ 4 := by
  unfold exteriorField
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun i _ => ?_).trans_eq (by norm_num)
  refine (norm_add_le _ _).trans ?_
  have h (z : Site t w) : ‖if z ∈ X then 0 else (η z : Amb n)‖ ≤ 1 := by
    split
    · simp
    · exact (mem_sphere_zero_iff_norm.mp (η z).property).le
  simpa only [one_add_one_eq_two] using add_le_add (h (x.val + step t w i))
    (h (x.val - step t w i))

theorem bond_dist {X : Finset (Site t w)} {x y : X}
    (h : bondCount (Subtype.val : X → Site t w) x y ≠ 0) :
    siteDist x.val y.val ≤ 1 := by
  classical
  by_contra! hd
  apply h
  unfold bondCount
  apply Finset.sum_eq_zero
  intro i _
  have hx : y.val ≠ x.val + step t w i := by
    intro e
    exact hd.not_ge (e ▸ PathGeometry.dist_step_le (x.val, i))
  have hy : x.val ≠ y.val + step t w i := by
    intro e
    exact hd.not_ge ((PathGeometry.dist_comm x.val y.val).trans_le
      (e ▸ PathGeometry.dist_step_le (y.val, i)))
  simp [hx, hy]

theorem box_score_data {β : ℝ} (hβ : 0 < β) (X P : Finset (Site t w))
    (η : Config (Site t w) n) (s : Site t w → ℝ) (hs : ∀ x, 0 < s x)
    (f : (X → Amb n) → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hP : ∀ u v, (∀ x : X, (x : Site t w) ∈ P → u x = v x) → f u = f v)
    (hrot : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ u, f (fun x => g (u x)) = f u)
    (d : ℝ) :
    IsScoreData β (bondCount (Subtype.val : X → Site t w)) (exteriorField X η)
      (fun u => d + f u) {x : X | x.val ∈ P} (fun _ => 0) (fun x : X => s x) := by
  refine ⟨hβ, ?_, ?_, contDiff_const.add hf, ?_, ?_, fun _ _ => rfl,
    fun _ _ _ _ => rfl, fun x => hs x⟩
  · intro x y
    unfold bondCount
    exact Finset.sum_congr rfl (fun _ _ => add_comm _ _)
  · intro x y
    unfold bondCount
    apply Finset.sum_nonneg
    intro i hi
    split <;> split <;> norm_num
  · intro u v h
    rw [hP u v h]
  · intro g _ u
    rw [hrot g u]

end SigmaModel.ScreenHoleLabelEnergy
