module

public import Phi44.Defs.S7.Torus
public import Phi44.Proofs.S12.Locality.Bonds
import Phi44.Proofs.S7.Coercive.Geometry

/-! Finite sums and directed bonds for the two site indices in (e.decay). -/

open Finset

namespace Phi44.Proofs

variable {X : Type*} [DecidableEq X]

/-- Row and column contributions to a matrix on pairs of indices. -/
@[expose] public def localityTensorMatrix {E : Type*} [AddZeroClass E]
    (R C : X → X → X → E) (a b : X × X) : E :=
  (if b.2 = a.2 then R a.2 a.1 b.1 else 0) +
    if b.1 = a.1 then C a.1 a.2 b.2 else 0

/-- Symmetry of the matrix follows from the symmetry along each coordinate. -/
public theorem locality_tensor_symm {E : Type*} [AddZeroClass E] {R C : X → X → X → E}
    (hR : ∀ i j k, R i j k = R i k j) (hC : ∀ i j k, C i j k = C i k j)
    (a b : X × X) : localityTensorMatrix R C a b = localityTensorMatrix R C b a := by
  rcases a with ⟨i, j⟩
  rcases b with ⟨k, l⟩
  by_cases h₁ : k = i <;> by_cases h₂ : l = j
  · subst k; subst l; rfl
  · subst k
    simp [localityTensorMatrix, h₂, Ne.symm h₂, hC i j l]
  · subst l
    simp [localityTensorMatrix, h₁, Ne.symm h₁, hR j i k]
  · simp [localityTensorMatrix, h₁, h₂, Ne.symm h₁, Ne.symm h₂]

variable [Fintype X]

/-- The row sum of the matrix on pairs consists of two one-index sums. -/
public theorem locality_tensor_sum {E : Type*} [AddCommMonoid E] (R C : X → X → X → E) (a : X × X) :
    (∑ b, localityTensorMatrix R C a b) = (∑ i, R a.2 a.1 i) + ∑ j, C a.1 a.2 j := by
  simp only [localityTensorMatrix, Fintype.sum_prod_type, sum_add_distrib]
  conv_lhs => arg 2; rw [sum_comm]
  simp

/-- The bond multiplicity on the product graph. -/
@[expose] public def localityTensorBonds {L : ℕ} (a b : TorusSite L × TorusSite L) : ℝ :=
  localityTensorMatrix (fun _ => localityBonds) (fun _ => localityBonds) a b

public theorem locality_tensor_bonds_nonneg {L : ℕ} (a b : TorusSite L × TorusSite L) :
    0 ≤ localityTensorBonds a b :=
  add_nonneg (by split_ifs; exacts [locality_bonds_nonneg .., le_rfl])
    (by split_ifs; exacts [locality_bonds_nonneg .., le_rfl])

public theorem locality_tensor_bonds_symm {L : ℕ} (a b : TorusSite L × TorusSite L) :
    localityTensorBonds a b = localityTensorBonds b a :=
  locality_tensor_symm (fun _ => locality_bonds_symm) (fun _ => locality_bonds_symm) _ _

public theorem locality_tensor_bonds_sum {L : ℕ} [NeZero L] (a : TorusSite L × TorusSite L) :
    ∑ b, localityTensorBonds a b = 16 := by
  simp only [localityTensorBonds, locality_tensor_sum, locality_bonds_sum]
  norm_num

/-- A nonzero edge changes at most one coordinate, by distance at most one. -/
public theorem locality_tensor_bond_cases {L : ℕ} (a b : TorusSite L × TorusSite L)
    (h : localityTensorBonds a b ≠ 0) :
    (a.2 = b.2 ∧ torusDist a.1 b.1 ≤ 1) ∨ (a.1 = b.1 ∧ torusDist a.2 b.2 ≤ 1) := by
  by_cases h₂ : b.2 = a.2
  · by_cases h₁ : b.1 = a.1
    · exact Or.inl ⟨h₂.symm, by rw [h₁]; simpa only [coercive_dist_self] using zero_le_one⟩
    · have h' : localityBonds a.1 b.1 ≠ 0 := by
        simpa only [localityTensorBonds, localityTensorMatrix, h₁, h₂, ite_true, ite_false, add_zero] using h
      exact Or.inl ⟨h₂.symm, locality_bonds_distance h'⟩
  · by_cases h₁ : b.1 = a.1
    · have h' : localityBonds a.2 b.2 ≠ 0 := by
        simpa only [localityTensorBonds, localityTensorMatrix, h₁, h₂, ite_true, ite_false, zero_add] using h
      exact Or.inr ⟨h₁.symm, locality_bonds_distance h'⟩
    · exact (h (by simp [localityTensorBonds, localityTensorMatrix, h₁, h₂])).elim

end Phi44.Proofs
