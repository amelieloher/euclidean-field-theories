module

public import SigmaModel.Proofs.Mob.ProjectionGram.LocalGeometry
public import SigmaModel.Proofs.Mob.ProjectionGram.CellPath
public import Mathlib.Analysis.MeanInequalities

/-! Finite-dimensional passage from fixed-vector moments to the operator norm at L5324 and L5330. -/

public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

theorem norm_le_columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ ∑ i, ‖toEuclideanLin A (EuclideanSpace.basisFun (Fin n) ℝ i)‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
  intro v
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h := b.sum_repr v
  change ‖toEuclideanLin A v‖ ≤ _
  calc
    _ = ‖∑ i, (b.repr v i) • toEuclideanLin A (b i)‖ := by
      simp_rw [← map_smul]
      rw [← map_sum, h]
    _ ≤ ∑ i, ‖(b.repr v i) • toEuclideanLin A (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖v‖ * ‖toEuclideanLin A (b i)‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, show b.repr v i = inner ℝ (b i) v from b.repr_apply_apply _ _]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      simpa using abs_real_inner_le_norm (b i) v
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

theorem norm_power_le_columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    ‖A‖ ^ p ≤ (n : ℝ) ^ (p - 1) *
      ∑ i, ‖toEuclideanLin A (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ p := by
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_le_columns A) (by linarith)).trans ?_
  simpa using Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := fun i => ‖toEuclideanLin A (EuclideanSpace.basisFun (Fin n) ℝ i)‖)
    hp (fun _ _ => norm_nonneg _)

theorem norm_le_entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ ∑ i, ∑ j, |A i j| := by
  refine (norm_le_columns A).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  have h : toEuclideanLin A (EuclideanSpace.basisFun (Fin n) ℝ j) =
      ∑ i, A i j • EuclideanSpace.basisFun (Fin n) ℝ i := by
    apply WithLp.ofLp_injective
    change A *ᵥ (EuclideanSpace.basisFun (Fin n) ℝ j).ofLp =
      (∑ i, A i j • EuclideanSpace.basisFun (Fin n) ℝ i).ofLp
    simp only [EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Matrix.mulVec_single_one, WithLp.ofLp_sum, WithLp.ofLp_smul]
    funext i
    simp [Matrix.col, Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, Finset.sum_ite_eq]
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_smul, Real.norm_eq_abs]

theorem transpose_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Amb n) :
    inner ℝ x (toEuclideanLin A.transpose y) = inner ℝ (toEuclideanLin A x) y := by
  have h : A.transpose = A.conjTranspose := by ext i j; simp
  rw [h, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

theorem gram_quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Amb n) :
    inner ℝ x (toEuclideanLin (A.transpose * A) x) = ‖toEuclideanLin A x‖ ^ 2 := by
  rw [action_mul, transpose_inner, real_inner_self_eq_norm_sq]

theorem projection_quad {n : ℕ} (e x : Amb n) (he : e = 0 ∨ ‖e‖ = 1) :
    inner ℝ x (toEuclideanLin (mobProjection e) x) = ‖toEuclideanLin (mobProjection e) x‖ ^ 2 := by
  have h := gram_quad (mobProjection e) x
  rw [projection_symm, projection_sq _ he] at h
  exact h

theorem entry_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
      (toEuclideanLin A (EuclideanSpace.basisFun (Fin n) ℝ j)) = A i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
  change (A *ᵥ Pi.single j 1) ⬝ᵥ Pi.single i 1 = A i j
  rw [Matrix.mulVec_single_one]
  simp [Matrix.col]

theorem entry_from_quads {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = A) (i j : Fin n) :
    let x := (1/2 : ℝ) • (EuclideanSpace.basisFun (Fin n) ℝ i + EuclideanSpace.basisFun (Fin n) ℝ j)
    let y := (1/2 : ℝ) • (EuclideanSpace.basisFun (Fin n) ℝ i - EuclideanSpace.basisFun (Fin n) ℝ j)
    A i j = inner ℝ x (toEuclideanLin A x) - inner ℝ y (toEuclideanLin A y) := by
  intro x y
  have h := transpose_inner A (EuclideanSpace.basisFun (Fin n) ℝ i)
    (EuclideanSpace.basisFun (Fin n) ℝ j)
  rw [hA] at h
  have hs : inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ j)
      (toEuclideanLin A (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (toEuclideanLin A (EuclideanSpace.basisFun (Fin n) ℝ j)) :=
    (real_inner_comm _ _).trans h.symm
  dsimp only [x,y]
  simp only [map_smul, map_add, map_sub, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, entry_inner] at hs ⊢
  linarith

end

end SigmaModel.MobProjectionGramAux
