module

public import Phi44.Proofs.P1.Walk.Geometry

/-! Adjacency sums for finite subsets of the lattice and for tori. -/

@[expose] public noncomputable section

open scoped Matrix

namespace Phi44.Proofs.Walk

/-- Extension by zero from a finite set. -/
def extend (S : Finset Site) (v : S → ℝ) (x : Site) : ℝ :=
  if h : x ∈ S then v ⟨x, h⟩ else 0

/-- The nonnegative adjacency coefficients, preserving multiplicities. -/
def adjacency {I X : Type*} [DecidableEq X] [Add X] (loc : I → X)
    (move : Direction → X) (i j : I) : ℝ :=
  ∑ d : Direction, if loc j = loc i + move d then 1 else 0

theorem adjacency_nonneg {I X : Type*} [DecidableEq X] [Add X] (loc : I → X)
    (move : Direction → X) (i j : I) : 0 ≤ adjacency loc move i j := by
  apply Finset.sum_nonneg
  intro d _
  split <;> norm_num

private theorem adjacency_apply {I X : Type*} [Fintype I] [DecidableEq X] [Add X] {loc : I → X}
    (hinj : Function.Injective loc) (move : Direction → X) (i : I)
    (w : X → ℝ) (hw : ∀ x, x ∉ Set.range loc → w x = 0) :
    ∑ j, adjacency loc move i j * w (loc j) = ∑ d, w (loc i + move d) := by
  classical
  simp only [adjacency, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : loc i + move d ∈ Set.range loc
  · obtain ⟨j, hj⟩ := h
    rw [← hj]
    simp only [hinj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · classical
    rw [hw _ h]
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (fun hj => h ⟨j, hj⟩)

theorem lattice_adj_apply (S : Finset Site) (i : S) (v : S → ℝ) :
    ∑ j : S, adjacency Subtype.val step i j * v j =
      ∑ d, extend S v ((i : Site) + step d) := by
  have he (j : S) : extend S v j = v j := by simp [extend]
  simp_rw [← he] at ⊢
  apply adjacency_apply Subtype.val_injective
  intro x hx
  exact dite_eq_right (fun h => hx ⟨⟨x, h⟩, rfl⟩)

theorem lattice_adj_sum_le (S : Finset Site) (i : S) :
    ∑ j : S, adjacency Subtype.val step i j ≤ 8 := by
  have h := lattice_adj_apply S i (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  calc
    _ ≤ ∑ _ : Direction, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      unfold extend
      split <;> norm_num
    _ = _ := by norm_num [Direction]

theorem lattice_lap_step (φ : Field) (x : Site) :
    latticeLaplacian φ x = (∑ d, φ (x + step d)) - 8 * φ x := by
  rw [sum_step]
  simp [latticeLaplacian, Finset.sum_sub_distrib, Finset.sum_const]
  ring

/-- The periodic displacement associated to a lattice step. -/
def torusStep (L : ℕ) (d : Direction) : TorusSite L := toTorusSite L (step d)

theorem torusStep_flip (L : ℕ) (d : Direction) :
    torusStep L (d.1, !d.2) = -torusStep L d := by
  rcases d with ⟨i, b⟩
  cases b <;> simp [torusStep, step, toTorusSite_neg]

theorem torus_lap_step (L : ℕ) [NeZero L] (φ : TorusField L) (x : TorusSite L) :
    (laplacian L *ᵥ φ) x = (∑ d, φ (x + torusStep L d)) - 8 * φ x := by
  rw [laplacian_mulVec_apply, Fintype.sum_prod_type]
  rw [Finset.sum_sub_distrib]
  simp [torusStep, step, toTorusSite_unit, toTorusSite_neg, sub_eq_add_neg, Finset.sum_const]
  ring

theorem torus_adj_apply (L : ℕ) [NeZero L] (i : TorusSite L) (w : TorusField L) :
    ∑ j, adjacency id (torusStep L) i j * w j = ∑ d, w (i + torusStep L d) :=
  adjacency_apply Function.injective_id (torusStep L) i w (by simp)

theorem torus_adj_sum (L : ℕ) [NeZero L] (i : TorusSite L) :
    ∑ j, adjacency id (torusStep L) i j = 8 := by
  simpa [Direction] using torus_adj_apply L i (fun _ => 1)

theorem torus_sum_step (L : ℕ) [NeZero L] (d : Direction) (w : TorusField L) :
    ∑ x, w (x + torusStep L d) = ∑ x, w x :=
  Equiv.sum_comp (Equiv.addRight (torusStep L d)) w

end Phi44.Proofs.Walk
