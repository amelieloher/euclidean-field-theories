module

public import SigmaModel.Proofs.Drift.MapRegularity.Observation
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Action vertices for `DriftMapRegularity`

The tensor, observation, and area terms of L2252–2261 are polynomials
in the fine and coarse chart coordinates, affine in the tensor input.
-/

public section

open Finset MvPolynomial

namespace SigmaModel.DriftMapRegularity

noncomputable section

private def coordBasis {d : ℕ} {J : Type} [DecidableEq J] (p : J × Fin d) : J → Amb d :=
  Pi.single p.1 (EuclideanSpace.single p.2 1)

private theorem coordExpansion {d : ℕ} {J : Type} [Fintype J] [DecidableEq J] (u : J → Amb d) :
    (∑ p : J × Fin d, u p.1 p.2 • coordBasis p) = u := by
  classical
  funext j
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_apply, coordBasis, Pi.single_apply, smul_ite]
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (u j)

private theorem diag_local_poly {d m : ℕ} {J I : Type} [Fintype J] [DecidableEq J]
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => J → Amb d) ℝ) (σ : J → I) :
    ∃ p : MvPolynomial (I × Fin d) ℝ, ∀ u : I → Amb d,
      p.eval (fun i => u i.1 i.2) = A (fun _ j => u (σ j)) := by
  classical
  refine ⟨∑ k : Fin m → J × Fin d, C (A (fun i => coordBasis (k i))) *
    ∏ a, X (σ (k a).1, (k a).2), fun u => ?_⟩
  simp only [eval_sum, eval_mul, eval_C, map_prod, eval_X]
  conv_rhs => rw [← coordExpansion (fun j => u (σ j))]
  rw [A.map_sum]
  exact sum_congr rfl fun k _ => (mul_comm _ _).trans (A.map_smul_univ _ _).symm

private theorem tensor_diag_poly {d m : ℕ} {X : Type} [Fintype X] (T : DriftTensor d X m)
    (hT : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ, ∀ w, T I w = A w)
    {Y : Type} :
    ∃ p : MvPolynomial ((X ⊕ Y) × Fin d) ℝ, ∀ u : X → Amb d, ∀ v : Y → Amb d,
      p.eval (fun i => Sum.elim u v i.1 i.2) = T.diag u := by
  classical
  choose A hA using hT
  refine ⟨∑ I : Fin m → X, ∑ k : Fin m → Fin d, C (A I (fun a =>
    EuclideanSpace.single (k a) 1)) * ∏ a, MvPolynomial.X (Sum.inl (I a), k a), fun u v => ?_⟩
  simp only [DriftTensor.diag, eval_sum, eval_mul, eval_C, map_prod, eval_X, Sum.elim_inl, hA]
  apply sum_congr rfl
  intro I _
  have hu (a : Fin m) : (∑ i, u (I a) i • EuclideanSpace.single i 1) = u (I a) := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (u (I a))
  conv_rhs => rw [← funext hu]
  rw [(A I).map_sum]
  exact sum_congr rfl fun k _ => (mul_comm _ _).trans ((A I).map_smul_univ _ _).symm

private theorem observation_poly {d : ℕ} {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y]
    [DecidableEq X] (weight : J → ℝ) (hw : ∑ k, weight k = 1) (site : Y → J → X) (m : ℕ) :
    ∃ p : MvPolynomial ((X ⊕ Y) × Fin d) ℝ, ∀ u : X → Amb d, ∀ v : Y → Amb d,
      p.eval (fun i => Sum.elim u v i.1 i.2) =
        driftChartTerm m (fun y x => ∑ k, if site y k = x then weight k else 0) u v := by
  classical
  obtain ⟨A, hA⟩ := chart_term_by_block (d := d) weight hw site m
  choose p hp using fun y : Y =>
    diag_local_poly A (Sum.elim (fun k => Sum.inl (site y k)) (fun _ => Sum.inr y))
  refine ⟨∑ y, p y, fun u v => ?_⟩
  rw [hA, eval_sum]
  apply sum_congr rfl
  intro y _
  rw [hp y (Sum.elim u v)]
  congr 1
  funext _ j
  cases j <;> rfl

/-- Both action terms have polynomials on each compatible torus, with the covariance
and the mean substitution still to be applied. -/
theorem action_polynomial {d : ℕ} {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y]
    [DecidableEq X] (weight : J → ℝ) (hw : ∑ k, weight k = 1) (site : Y → J → X)
    (T : DriftTensors d X)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ, ∀ w, T.G I w = A w) :
    ∃ p q : MvPolynomial ((X ⊕ Y) × Fin d) ℝ, ∀ u : X → Amb d, ∀ v : Y → Amb d,
      (p.eval (fun i => Sum.elim u v i.1 i.2), q.eval (fun i => Sum.elim u v i.1 i.2)) =
        driftActionTerms (fun y x => ∑ k, if site y k = x then weight k else 0) T u v := by
  classical
  obtain ⟨p, hp⟩ := tensor_diag_poly (Y := Y) T.F hF
  obtain ⟨q, hq⟩ := tensor_diag_poly (Y := Y) T.G hG
  obtain ⟨o, ho⟩ := observation_poly (d := d) weight hw site 4
  obtain ⟨o', ho'⟩ := observation_poly (d := d) weight hw site 6
  let S (x : X) : MvPolynomial ((X ⊕ Y) × Fin d) ℝ := ∑ j, MvPolynomial.X (Sum.inl x, j) ^ 2
  refine ⟨C (1 / 24) * p + o - C (1 / 2) * ∑ x, S x,
    C (1 / 720) * q + o' - C (1 / 4) * ∑ x, S x ^ 2, fun u v => ?_⟩
  have hS (x : X) : (S x).eval (fun i => Sum.elim u v i.1 i.2) = ‖u x‖ ^ 2 := by
    simp [S, EuclideanSpace.real_norm_sq_eq]
  simp only [driftActionTerms, eval_mul, eval_C, map_sub, eval_add, eval_sum, hp, hq, ho, ho',
    hS, map_pow, ← pow_mul, div_eq_inv_mul, mul_one]

end

end SigmaModel.DriftMapRegularity
