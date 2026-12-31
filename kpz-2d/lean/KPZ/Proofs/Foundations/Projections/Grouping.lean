module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Energy of a finite family of commuting orthogonal projections

Split at one index into the range and the kernel of its projection. The range
contribution obeys the grouping inequality on the smaller family. For the kernel
contribution the grouping inequality is exactly bounded by the sum of residual
energies on the smaller family, which is proved by the same induction.
-/

open scoped InnerProductSpace BigOperators

namespace KPZ.Foundations

variable {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem split_energy (R L : H →ₗ[ℝ] H)
    (hself : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, R y⟫_ℝ)
    (hidem : ∀ x, R (R x) = R x) (hcomm : ∀ x, R (L x) = L (R x)) (x : H) :
    ‖L x‖ ^ 2 = ‖L (R x)‖ ^ 2 + ‖L (x - R x)‖ ^ 2 := by
  have hr : R (L (R x)) = L (R x) := by rw [hcomm, hidem]
  have hz : R (L (x - R x)) = 0 := by rw [hcomm, map_sub, hidem, sub_self, map_zero]
  have horth : ⟪L (R x), L (x - R x)⟫_ℝ = 0 := by
    rw [← hr, hself, hz, inner_zero_right]
  simp only [pow_two]
  rw [← norm_add_sq_eq_norm_sq_add_norm_sq_real horth, ← map_add]
  rw [add_comm (R x), sub_add_cancel]

/-- The first inequality controls the group residual by individual residuals.
The second controls the sum of residuals after removing the single-index components. -/
public theorem projection_group_bounds (E : Finset ι → H →ₗ[ℝ] H)
    (hcomp : ∀ A B x, E A (E B x) = E (A ∪ B) x)
    (hself : ∀ A x y, ⟪E A x, y⟫_ℝ = ⟪x, E A y⟫_ℝ)
    (B : Finset ι) (x : H) (hx : E ∅ x = x) :
    let D : Finset ι → H →ₗ[ℝ] H := fun A => LinearMap.id - E A
    ‖D B x‖ ^ 2 ≤ ∑ j ∈ B, ‖D {j} x‖ ^ 2 ∧
    (∑ j ∈ B, ‖D (B.erase j) (D {j} x)‖ ^ 2) ≤
      2 * ((∑ j ∈ B, ‖D {j} x‖ ^ 2) - ‖D B x‖ ^ 2) := by
  let D : Finset ι → H →ₗ[ℝ] H := fun A => LinearMap.id - E A
  change ‖D B x‖ ^ 2 ≤ ∑ j ∈ B, ‖D {j} x‖ ^ 2 ∧
    (∑ j ∈ B, ‖D (B.erase j) (D {j} x)‖ ^ 2) ≤
      2 * ((∑ j ∈ B, ‖D {j} x‖ ^ 2) - ‖D B x‖ ^ 2)
  have d_apply (A : Finset ι) (u : H) : D A u = u - E A u := rfl
  induction B using Finset.induction_on generalizing x with
  | empty => simp [d_apply, hx]
  | @insert i B hi ih =>
    let R := E {i}
    let y := R x
    let z := x - y
    have hR (u : H) : R (R u) = R u := by
      exact (hcomp {i} {i} u).trans (by rw [Finset.union_self])
    have hcomm (A : Finset ι) (u : H) : R (D A u) = D A (R u) := by
      simp only [d_apply, map_sub, R, hcomp, Finset.union_comm {i} A]
    have hy : E ∅ y = y := by simp only [y, R, hcomp, Finset.empty_union]
    have hz : E ∅ z = z := by rw [map_sub, hx, hy]
    have Ry : R y = y := hR x
    have Rz : R z = 0 := by rw [map_sub, Ry, sub_self]
    have hsplit (A : Finset ι) :
        ‖D A x‖ ^ 2 = ‖D A y‖ ^ 2 + ‖D A z‖ ^ 2 :=
      split_energy R (D A) (hself {i}) hR (hcomm A) x
    have hsplit₂ (A C : Finset ι) :
        ‖D A (D C x)‖ ^ 2 = ‖D A (D C y)‖ ^ 2 + ‖D A (D C z)‖ ^ 2 :=
      split_energy R (D A ∘ₗ D C) (hself {i}) hR
        (fun u => by simp only [LinearMap.comp_apply, hcomm]) x
    have hkeep (A : Finset ι) (u : H) :
        E (insert i A) u = E A (R u) := by
      change E (insert i A) u = E A (E {i} u)
      rw [hcomp, Finset.union_comm, Finset.singleton_union]
    have hgroup : ‖D (insert i B) x‖ ^ 2 = ‖D B y‖ ^ 2 + ‖z‖ ^ 2 := by
      rw [hsplit]
      simp only [hkeep, Ry, Rz, map_zero, sub_zero, d_apply]
    have hsingle : ‖D {i} x‖ ^ 2 = ‖z‖ ^ 2 := rfl
    have hsum : (∑ j ∈ insert i B, ‖D {j} x‖ ^ 2) =
        ‖z‖ ^ 2 + (∑ j ∈ B, ‖D {j} y‖ ^ 2) + ∑ j ∈ B, ‖D {j} z‖ ^ 2 := by
      rw [Finset.sum_insert hi, hsingle]
      simp_rw [hsplit, Finset.sum_add_distrib, add_assoc]
    have hterm (j : ι) (hj : j ∈ B) :
        ‖D ((insert i B).erase j) (D {j} x)‖ ^ 2 =
          ‖D (B.erase j) (D {j} y)‖ ^ 2 + ‖D {j} z‖ ^ 2 := by
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [hsplit₂, Finset.erase_insert_of_ne hji.symm]
      simp only [d_apply (insert i (B.erase j)), hkeep, hcomm, Ry, Rz, map_zero, sub_zero,
        d_apply (B.erase j)]
    have hinter : (∑ j ∈ insert i B, ‖D ((insert i B).erase j) (D {j} x)‖ ^ 2) =
        ‖D B z‖ ^ 2 + (∑ j ∈ B, ‖D (B.erase j) (D {j} y)‖ ^ 2) +
          ∑ j ∈ B, ‖D {j} z‖ ^ 2 := by
      rw [Finset.sum_insert hi, Finset.erase_insert hi]
      change ‖D B z‖ ^ 2 + _ = _
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_assoc]
    obtain ⟨hy₁, hy₂⟩ := ih y hy
    have hz₁ := (ih z hz).1
    rw [hgroup, hsum, hinter]
    constructor
    · have hnonneg : 0 ≤ ∑ j ∈ B, ‖D {j} z‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith only [hy₁, hnonneg]
    · linarith only [hy₂, hz₁]

end KPZ.Foundations
