module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Maximisers with the fewest nonconstant bonds

The combinatorial half of the theorem of Fröhlich, Simon and Spencer (`paper/phi44eps.tex`, line 1083), for a finite set `X` with a relation `S` ("bond") and a positive functional `Z` of the functions on `X`. Suppose that
for every bond there is a reflection `ϑ` with a half `P` that contains exactly one end of it, such that every bond between the halves joins mirror images, and `Z(u)² ≤ Z(u₊) Z(u₋)`. Then `Z(v)` is at most the value of `Z` at
some function that is constant along all bonds (`exists_constant_ge`).

Among the finitely many functions with values in the range of `v` take the maximisers of `Z`, and among them one with the fewest bonds along which it changes. If it changes along a bond, then `u₊` and `u₋` for a reflection across
this bond are maximisers as well, and `jumps u₊ + jumps u₋ < 2 jumps u`.
-/

public section

open Finset

namespace Phi44Eps.Proofs

namespace GaussianDomination

variable {X : Type} [Fintype X]

open Classical in
/-- The number of the bonds along which `u` changes. -/
private noncomputable def jumps (S : X → X → Prop) (u : X → ℝ) : ℕ := ∑ p : X × X, if S p.1 p.2 ∧ u p.1 ≠ u p.2 then 1 else 0

/-- `ϑ` is a reflection with the half `P`, for the bonds `S`. -/
structure IsBondReflection (S : X → X → Prop) (ϑ : X → X) (P : X → Prop) : Prop where
  involutive : ∀ x, ϑ (ϑ x) = x
  swap : ∀ x, P (ϑ x) ↔ ¬P x
  map : ∀ x y, S x y → S (ϑ x) (ϑ y)
  cross : ∀ x y, S x y → ¬(P x ↔ P y) → ϑ x = y

open Classical in
private theorem jumps_lt {S : X → X → Prop} {ϑ : X → X} {P : X → Prop} (hr : IsBondReflection S ϑ P) (u : X → ℝ) {x y : X} (hS : S x y)
    (hP : ¬(P x ↔ P y)) (hu : u x ≠ u y) :
    jumps S (fun x => if P x then u x else u (ϑ x)) + jumps S (fun x => if P x then u (ϑ x) else u x) < 2 * jumps S u := by
  have hre : jumps S u = ∑ p : X × X, if S (ϑ p.1) (ϑ p.2) ∧ u (ϑ p.1) ≠ u (ϑ p.2) then 1 else 0 := by
    let e : X ≃ X := ⟨ϑ, ϑ, hr.involutive, hr.involutive⟩
    exact (Equiv.sum_comp (e.prodCongr e) fun p : X × X => if S p.1 p.2 ∧ u p.1 ≠ u p.2 then 1 else 0).symm
  have hcross {x y : X} (h : S x y) (h' : ¬(P x ↔ P y)) : ϑ x = y ∧ ϑ y = x := by
    have h1 := hr.cross x y h h'
    exact ⟨h1, by rw [← h1, hr.involutive]⟩
  rw [two_mul]
  nth_rw 2 [hre]
  simp only [jumps, ← sum_add_distrib]
  refine sum_lt_sum (fun p _ => ?_) ⟨(x, y), mem_univ _, ?_⟩
  · by_cases h : S p.1 p.2
    · have h' := hr.map _ _ h
      by_cases h1 : P p.1 <;> by_cases h2 : P p.2
      · simp only [h, h', h1, h2, true_and, ite_true, le_refl]
      · obtain ⟨e1, e2⟩ := hcross h (by simp [h1, h2])
        simp [h1, h2, e1, e2]
      · obtain ⟨e1, e2⟩ := hcross h (by simp [h1, h2])
        simp [h1, h2, e1, e2]
      · simp only [h, h', h1, h2, true_and, ite_false]
        rw [add_comm]
    · simp [h]
  · obtain ⟨e1, e2⟩ := hcross hS hP
    by_cases h1 : P x <;> by_cases h2 : P y
    · exact absurd (by simp [h1, h2]) hP
    · simp [h1, h2, e1, e2, hS, hu]
    · simp [h1, h2, e1, e2, hS, hu]
    · exact absurd (by simp [h1, h2]) hP

/-- If the product of two numbers below a maximum `m > 0` is at least `m²`, both are the maximum. -/
private theorem eq_max_of_sq_le {m a b : ℝ} (hm : 0 < m) (hb : 0 < b) (ham : a ≤ m) (hbm : b ≤ m) (h : m ^ 2 ≤ a * b) : a = m := by
  by_contra hne
  have h1 : a * b < m * b := mul_lt_mul_of_pos_right (lt_of_le_of_ne ham hne) hb
  have h2 : m * b ≤ m * m := mul_le_mul_of_nonneg_left hbm hm.le
  rw [pow_two] at h
  linarith

open Classical in
/-- **Domination by a function that is constant along the bonds.** -/
theorem exists_constant_ge {S : X → X → Prop} {Z : (X → ℝ) → ℝ} (hZ : ∀ u, 0 < Z u)
    (hS : ∀ x y, S x y → ∃ (ϑ : X → X) (P : X → Prop), IsBondReflection S ϑ P ∧ ¬(P x ↔ P y) ∧
      ∀ u, Z u ^ 2 ≤ Z (fun x => if P x then u x else u (ϑ x)) * Z (fun x => if P x then u (ϑ x) else u x)) (v : X → ℝ) :
    ∃ u, (∀ x y, S x y → u x = u y) ∧ Z v ≤ Z u := by
  let T : Set (X → ℝ) := {u | ∀ x, u x ∈ Set.range v}
  have hT : T.Finite := Set.Finite.pi' fun _ => Set.finite_range v
  have hvT : v ∈ T := fun x => ⟨x, rfl⟩
  obtain ⟨m, hmT, hm⟩ := Set.exists_max_image T Z hT ⟨v, hvT⟩
  obtain ⟨u, ⟨huT, huZ⟩, hu⟩ := Set.exists_min_image {u ∈ T | Z u = Z m} (jumps S) (hT.subset (Set.sep_subset _ _)) ⟨m, hmT, rfl⟩
  refine ⟨u, fun x y hxy => ?_, huZ ▸ hm v hvT⟩
  by_contra hne
  obtain ⟨ϑ, P, hr, hP, hle⟩ := hS x y hxy
  have h1 : (fun x => if P x then u x else u (ϑ x)) ∈ T := fun x => by
    dsimp only
    split_ifs
    exacts [huT _, huT _]
  have h2 : (fun x => if P x then u (ϑ x) else u x) ∈ T := fun x => by
    dsimp only
    split_ifs
    exacts [huT _, huT _]
  have h := hle u
  rw [huZ] at h
  have e1 := eq_max_of_sq_le (hZ m) (hZ _) (hm _ h1) (hm _ h2) h
  have e2 := eq_max_of_sq_le (hZ m) (hZ _) (hm _ h2) (hm _ h1) (h.trans_eq (mul_comm _ _))
  have hlt := jumps_lt hr u hxy hP hne
  have l1 := hu _ ⟨h1, e1⟩
  have l2 := hu _ ⟨h2, e2⟩
  omega

end GaussianDomination

end Phi44Eps.Proofs
