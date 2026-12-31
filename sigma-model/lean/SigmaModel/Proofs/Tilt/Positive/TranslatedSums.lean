module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max

/-!
# Translated finite averages (P2:L5375)
-/

public section

open Finset

namespace SigmaModel.TiltPositive

/-- A uniform bound on translated averages controls the sum on any set of targets.
The shifts only need to contain all differences of targets and averaging sites. -/
theorem sum_le_of_translated_sums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (D B Q : Finset G) (hB : B.Nonempty)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (ε : ℝ)
    (hQ : ∀ x ∈ D, ∀ y ∈ B, x-y ∈ Q)
    (havg : ∀ z ∈ Q, ∑ y ∈ B, f (z+y) ≤ B.card * ε) :
    ∑ x ∈ D, f x ≤ Q.card * ε := by
  have h (y : G) (hy : y ∈ B) : ∑ x ∈ D, f x ≤ ∑ z ∈ Q, f (z+y) := by
    have hsub : D.image (fun x => x-y) ⊆ Q := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact hQ x hx y hy
    calc
      _ = ∑ z ∈ D.image (fun x => x-y), f (z+y) := by
        rw [sum_image (fun a _ b _ h => (sub_left_inj.mp h))]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hf (z+y))
  have hsum := sum_le_sum (s := B) h
  have hr : (∑ y ∈ B, ∑ z ∈ Q, f (z+y)) = ∑ z ∈ Q, ∑ y ∈ B, f (z+y) :=
    sum_comm
  rw [hr] at hsum
  have hu := sum_le_sum (s := Q) havg
  simp only [sum_const, nsmul_eq_mul] at hsum hu
  have hpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ ∑ z ∈ Q, ∑ y ∈ B, f (z+y) := hsum
    _ ≤ Q.card * (B.card * ε) := hu
    _ = _ := by ac_rfl

/-- The sum of fibre averages is bounded by any common bound for one choice per fibre. -/
theorem sum_averages_le_of_selection {I X : Type*} [Fintype I]
    (S : I → Finset X) (hS : ∀ i, (S i).Nonempty) (f : I → X → ℝ) {K : ℝ}
    (hK : ∀ x : ∀ i, S i, (∑ i, f i (x i)) ≤ K) :
    (∑ i, (∑ x ∈ S i, f i x) / (S i).card) ≤ K := by
  classical
  choose x hx hmax using fun i => exists_max_image (S i) (f i) (hS i)
  have h (i : I) : (∑ y ∈ S i, f i y) / (S i).card ≤ f i (x i) := by
    have hp : (0 : ℝ) < (S i).card := by exact_mod_cast (hS i).card_pos
    apply (div_le_iff₀ hp).2
    simpa [mul_comm] using sum_le_sum (s := S i) (fun y hy => hmax i y hy)
  exact (sum_le_sum fun i _ => h i).trans (hK fun i => ⟨x i, hx i⟩)

end SigmaModel.TiltPositive

