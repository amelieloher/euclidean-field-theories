module

public import SigmaModel.Statements.Bg.Lattice.Lattice
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Shortest period and local quotient injectivity

`LatticeShortest` supplies the shortest period and patch injectivity at L6899–L6905,
similarity scaling for L6643–L6652, and the orthogonal-column formula at L7110.


-/

public section

open scoped BigOperators

namespace SigmaModel.Bg

open scoped Matrix

private lemma radius_sq (x : Lattice) : latticeRadius x ^ 2 = ((x ⬝ᵥ x : ℤ) : ℝ) := by
  unfold latticeRadius
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Fin.sum_univ_two, sq]

private lemma radius_nonneg (x : Lattice) : 0 ≤ latticeRadius x := norm_nonneg _

private lemma dot_self_eq (x : Lattice) : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by
  simp [dotProduct, Fin.sum_univ_two, sq]

private lemma dot_self_pos {x : Lattice} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  rw [dot_self_eq]
  by_cases h : x 0 = 0
  · have h' : x 1 ≠ 0 := by
      intro h'
      apply hx
      funext i
      fin_cases i
      · exact h
      · exact h'
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

private lemma step_ne_zero (i : Fin 2) : latticeStep i ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [latticeStep] at hi

private lemma exists_shortest (D : Matrix (Fin 2) (Fin 2) ℤ)
    (hD : D.det ≠ 0) :
    ∃ z : Lattice, z ≠ 0 ∧ 0 < latticeRadius (D *ᵥ z) ∧
      ∀ y : Lattice, y ≠ 0 → latticeRadius (D *ᵥ z) ≤ latticeRadius (D *ᵥ y) := by
  classical
  let weight (x : Lattice) := ((D *ᵥ x) ⬝ᵥ (D *ᵥ x) : ℤ).toNat
  have hw : ∃ n : ℕ, ∃ x : Lattice, x ≠ 0 ∧ weight x = n :=
    ⟨_, latticeStep 0, step_ne_zero 0, rfl⟩
  have hpos (x : Lattice) (hx : x ≠ 0) : 0 < (D *ᵥ x) ⬝ᵥ (D *ᵥ x) :=
    dot_self_pos (fun h => hx (Matrix.mulVec_injective_of_det_ne_zero hD
      (h.trans (Matrix.mulVec_zero D).symm)))
  have hcast (x : Lattice) (hx : x ≠ 0) :
      (weight x : ℤ) = (D *ᵥ x) ⬝ᵥ (D *ᵥ x) :=
    Int.toNat_of_nonneg (hpos x hx).le
  obtain ⟨z, hz, hwz⟩ := Nat.find_spec hw
  refine ⟨z, hz, ?_, fun y hy => ?_⟩
  · have hp : 0 < latticeRadius (D *ᵥ z) ^ 2 := by
      rw [radius_sq]
      exact_mod_cast hpos z hz
    by_contra! h
    rw [le_antisymm h (radius_nonneg _), zero_pow (by decide : (2 : ℕ) ≠ 0)] at hp
    exact (lt_irrefl 0) hp
  · have hn : weight z ≤ weight y := hwz.trans_le (Nat.find_min' hw ⟨y, hy, rfl⟩)
    have hi : (weight z : ℤ) ≤ (weight y : ℤ) := by exact_mod_cast hn
    rw [hcast z hz, hcast y hy] at hi
    apply (sq_le_sq₀ (radius_nonneg _) (radius_nonneg _)).mp
    rw [radius_sq, radius_sq]
    exact_mod_cast hi

private lemma radius_similarity (W D : Matrix (Fin 2) (Fin 2) ℤ) (l : ℕ)
    (hW : Wᵀ * W = ((l : ℤ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) (z : Lattice) :
    latticeRadius ((W * D) *ᵥ z) = (l : ℝ) * latticeRadius (D *ᵥ z) := by
  apply (sq_eq_sq₀ (radius_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (radius_nonneg _))).mp
  rw [mul_pow, radius_sq, radius_sq, ← Matrix.mulVec_mulVec]
  have h : (W *ᵥ (D *ᵥ z)) ⬝ᵥ (W *ᵥ (D *ᵥ z)) =
      (l : ℤ) ^ 2 * ((D *ᵥ z) ⬝ᵥ (D *ᵥ z)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hW,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
  rw [h]
  push_cast
  ring

private lemma orthogonal_length_sq (D : Matrix (Fin 2) (Fin 2) ℤ) (z : Lattice)
    (h : (∑ i, D i 0 * D i 1) = 0) :
    (D *ᵥ z) ⬝ᵥ (D *ᵥ z) =
      z 0 ^ 2 * (D.col 0 ⬝ᵥ D.col 0) + z 1 ^ 2 * (D.col 1 ⬝ᵥ D.col 1) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.col, Matrix.transpose_apply] at h ⊢
  linear_combination 2 * z 0 * z 1 * h

private lemma min_col_le_radius (D : Matrix (Fin 2) (Fin 2) ℤ) {z : Lattice}
    (hz : z ≠ 0) (h : (∑ i, D i 0 * D i 1) = 0) :
    min (latticeRadius (D *ᵥ latticeStep 0)) (latticeRadius (D *ᵥ latticeStep 1)) ≤
      latticeRadius (D *ᵥ z) := by
  have hstep (i : Fin 2) : D *ᵥ latticeStep i = D.col i := Matrix.mulVec_single_one _ _
  simp only [hstep]
  have hsq : latticeRadius (D *ᵥ z) ^ 2 =
      (z 0 : ℝ) ^ 2 * latticeRadius (D.col 0) ^ 2 +
      (z 1 : ℝ) ^ 2 * latticeRadius (D.col 1) ^ 2 := by
    rw [radius_sq, radius_sq, radius_sq, orthogonal_length_sq D z h]
    push_cast
    rfl
  have hcoef {k : ℤ} (hk : k ≠ 0) : 1 ≤ (k : ℝ) ^ 2 := by
    have hp : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    have hi : 1 ≤ k ^ 2 := by omega
    exact_mod_cast hi
  by_cases h0 : z 0 = 0
  · have h1 : z 1 ≠ 0 := by
      intro h1
      apply hz
      funext i
      fin_cases i
      · exact h0
      · exact h1
    refine (min_le_right _ _).trans
      ((sq_le_sq₀ (radius_nonneg _) (radius_nonneg _)).mp ?_)
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_right (hcoef h1) (sq_nonneg (latticeRadius (D.col 1))),
      mul_nonneg (sq_nonneg (z 0 : ℝ)) (sq_nonneg (latticeRadius (D.col 0)))]
  · refine (min_le_left _ _).trans
      ((sq_le_sq₀ (radius_nonneg _) (radius_nonneg _)).mp ?_)
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_right (hcoef h0) (sq_nonneg (latticeRadius (D.col 0))),
      mul_nonneg (sq_nonneg (z 1 : ℝ)) (sq_nonneg (latticeRadius (D.col 1)))]

theorem LatticeShortest.proof : LatticeShortest.Stmt := by
  intro D hD
  obtain ⟨z, hz, hp, hmin⟩ := exists_shortest D hD
  refine ⟨_, hp, hmin, ⟨z, hz, rfl⟩, ?_, ?_, ?_⟩
  · intro W l _ hW
    refine ⟨fun y hy => ?_, z, hz, radius_similarity W D l hW z⟩
    rw [radius_similarity W D l hW]
    exact mul_le_mul_of_nonneg_left (hmin y hy) (Nat.cast_nonneg _)
  · intro h
    exact le_antisymm (le_min (hmin _ (step_ne_zero 0)) (hmin _ (step_ne_zero 1)))
      (min_col_le_radius D hz h)
  · intro x y hxy heq
    obtain ⟨v, hv⟩ := QuotientAddGroup.eq_iff_sub_mem.mp heq
    change D *ᵥ v = x - y at hv
    have hv0 : v = 0 := by
      by_contra hv0
      exact ((hv ▸ hmin v hv0).not_gt hxy)
    rw [hv0, Matrix.mulVec_zero] at hv
    exact sub_eq_zero.mp hv.symm

end SigmaModel.Bg
