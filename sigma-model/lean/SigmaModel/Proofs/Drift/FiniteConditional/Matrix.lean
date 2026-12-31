module

public import SigmaModel.Statements.Drift.FiniteParts
import Mathlib.Tactic.Ring

/-! # DriftFiniteConditional, L2219–2224 and L2250–2258.
The scalar completion of the square is copied from
`SigmaModel/Proofs/Drift/FiniteExpansion/Joint.lean`. -/

public section

open Matrix Finset
open scoped Matrix Kronecker

namespace SigmaModel.DriftFiniteConditionalAux

noncomputable section

theorem complete_square {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (K : Matrix X X ℝ) (Q : Matrix Y X ℝ) (u : X → ℝ) (v : Y → ℝ)
    (hA : (K + Qᵀ * Q).PosDef) :
    let A := K + Qᵀ * Q
    let P := A⁻¹ * Qᵀ
    let p := P *ᵥ v
    let S := 1 - Q * P
    u ⬝ᵥ (K *ᵥ u) + (v - Q *ᵥ u) ⬝ᵥ (v - Q *ᵥ u) =
      (u - p) ⬝ᵥ (A *ᵥ (u - p)) + v ⬝ᵥ (S *ᵥ v) := by
  intro A P p S
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hp : A *ᵥ p = Qᵀ *ᵥ v := by
    dsimp only [P, p]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet,
      Matrix.one_mul]
  have hsym : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hc : p ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ p) := by
    simpa only [hsym] using Matrix.dotProduct_transpose_mulVec A p u
  have hS : S *ᵥ v = v - Q *ᵥ p := by
    simp only [S, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, p]
  have hK : A *ᵥ u = K *ᵥ u + Qᵀ *ᵥ (Q *ᵥ u) := by
    simp only [A, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  simp only [hS, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [hc, hp, hK, dotProduct_add]
  simp only [Matrix.dotProduct_transpose_mulVec]
  rw [dotProduct_comm (Q *ᵥ u) v]
  ring

@[expose] def coordinates {d : ℕ} {X : Type} (u : X → Amb d) : X × Fin d → ℝ :=
  fun i => u i.1 i.2

@[expose] def field {d : ℕ} {X : Type} (z : X × Fin d → ℝ) : X → Amb d :=
  fun x => WithLp.toLp 2 (fun j => z (x, j))

@[expose] def prediction {d : ℕ} {X Y : Type} [Fintype Y] (P : Matrix X Y ℝ) (v : Y → Amb d) :
    X → Amb d := fun x => ∑ y, P x y • v y

theorem field_coordinates {d : ℕ} {X : Type} (z : X → Amb d) :
    field (coordinates z) = z := by
  funext x
  rfl

theorem field_add {d : ℕ} {X : Type} (z w : X × Fin d → ℝ) :
    field (z + w) = field z + field w := rfl

theorem field_sub {d : ℕ} {X : Type} (z w : X × Fin d → ℝ) :
    field (z - w) = field z - field w := rfl

theorem prediction_apply {d : ℕ} {X Y : Type} [Fintype Y]
    (P : Matrix X Y ℝ) (v : Y → Amb d) (x : X) (i : Fin d) :
    prediction P v x i = ∑ y, P x y * v y i := by
  simp [prediction, WithLp.ofLp_sum, smul_eq_mul]

theorem quadratic_components {d : ℕ} {X : Type} [Fintype X]
    (A : Matrix X X ℝ) (u : X → Amb d) :
    2 * driftFiniteQuadratic A u =
      ∑ i : Fin d, (fun x => u x i) ⬝ᵥ (A *ᵥ fun x => u x i) := by
  unfold driftFiniteQuadratic
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    Matrix.mulVec_apply, Matrix.row, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem quadratic_kronecker {d : ℕ} {X : Type} [Fintype X]
    (A : Matrix X X ℝ) (z : X × Fin d → ℝ) :
    driftFiniteQuadratic A (field z) =
      z ⬝ᵥ ((A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ z) / 2 := by
  have h (x : X) (c : Fin d) :
      ((A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ z) (x, c) =
        ∑ y : X, A x y * z (y, c) := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    simp [one_apply, mul_ite, ite_mul, eq_comm (a := c)]
  unfold driftFiniteQuadratic
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    field, mul_sum]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [h, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun c _ => by ring

private theorem observation_components {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (Q : Matrix Y X ℝ) (u : X → Amb d) (v : Y → Amb d) :
    (∑ y, ‖v y - ∑ x, Q y x • u x‖ ^ 2) =
      ∑ i : Fin d, let w := (fun y => v y i) - Q *ᵥ (fun x => u x i)
        w ⬝ᵥ w := by
  simp only [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => sq _

theorem complete_square_field {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ}
    (K : Matrix X X ℝ) (Q : Matrix Y X ℝ) (u : X → Amb d) (v : Y → Amb d)
    (hH : (K + Qᵀ * Q).PosDef) :
    let H := K + Qᵀ * Q
    let P := H⁻¹ * Qᵀ
    driftFiniteQuadratic K u + (∑ y, ‖v y - ∑ x, Q y x • u x‖ ^ 2) / 2 =
      driftFiniteQuadratic H (u - prediction P v) +
        driftFiniteQuadratic (1 - Q * P) v := by
  intro H P
  apply (mul_right_inj' (show (2 : ℝ) ≠ 0 by norm_num)).mp
  rw [mul_add, mul_add, quadratic_components, quadratic_components, quadratic_components,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), observation_components,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hp : (fun x => (u - prediction P v) x i) =
      (fun x => u x i) - P *ᵥ (fun y => v y i) := by
    funext x
    simp only [Pi.sub_apply, WithLp.ofLp_sub, prediction_apply, Matrix.mulVec_apply,
      Matrix.row, dotProduct]
  rw [hp]
  exact complete_square K Q (fun x => u x i) (fun y => v y i) hH

end

end SigmaModel.DriftFiniteConditionalAux
