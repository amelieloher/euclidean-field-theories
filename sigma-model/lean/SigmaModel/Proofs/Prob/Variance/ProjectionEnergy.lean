module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Residual energy of commuting orthogonal projections, P2:L6143–6146.
Adapted from the formalization of the KPZ papers, KPZ/Proofs/Foundations/Projections/Grouping.lean,
Apache License 2.0. -/

public section

open scoped InnerProductSpace BigOperators

namespace SigmaModel.ProbVariance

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

/-- The residual energy of a joint projection is bounded by the sum of single
projection residual energies. -/
theorem projection_residual_le (E : Finset ι → H →ₗ[ℝ] H)
    (hcomp : ∀ A B x, E A (E B x) = E (A ∪ B) x)
    (hself : ∀ A x y, ⟪E A x, y⟫_ℝ = ⟪x, E A y⟫_ℝ)
    (B : Finset ι) (x : H) (hx : E ∅ x = x) :
    ‖x - E B x‖ ^ 2 ≤ ∑ j ∈ B, ‖x - E {j} x‖ ^ 2 := by
  let D : Finset ι → H →ₗ[ℝ] H := fun A => LinearMap.id - E A
  have d_apply (A : Finset ι) (u : H) : D A u = u - E A u := rfl
  simp_rw [← d_apply]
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
    have Ry : R y = y := hR x
    have Rz : R z = 0 := by rw [map_sub, Ry, sub_self]
    have hsplit (A : Finset ι) :
        ‖D A x‖ ^ 2 = ‖D A y‖ ^ 2 + ‖D A z‖ ^ 2 :=
      split_energy R (D A) (hself {i}) hR (hcomm A) x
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
    rw [hgroup, hsum]
    have hnonneg : 0 ≤ ∑ j ∈ B, ‖D {j} z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [ih y hy, hnonneg]

end SigmaModel.ProbVariance
