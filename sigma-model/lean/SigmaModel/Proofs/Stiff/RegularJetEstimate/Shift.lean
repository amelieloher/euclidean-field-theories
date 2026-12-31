module

public import SigmaModel.Proofs.Stiff.RegularJetEstimate.FrameEq

/-!
# `RegularJetEstimate`: the completed square at the predicted field

P2:L2712–2713. At the predicted field the term of degree two of the pole chart potential has no
part linear in the fluctuation, and its quadratic part is that of the precision.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Matrix

namespace SigmaModel.RegularJetEstimate

/-- A quadratic form with an observation, shifted by the prediction. -/
theorem shift_quadratic {m n : Type*} [Fintype m] [Fintype n] (K A : Matrix n n ℝ)
    (Q : Matrix m n ℝ) (P : Matrix n m ℝ) (hA : A = K + Qᵀ * Q) (hAs : Aᵀ = A)
    (hAP : A * P = Qᵀ) (β : m → ℝ) (b : n → ℝ) :
    (P *ᵥ β + b) ⬝ᵥ (K *ᵥ (P *ᵥ β + b)) +
        (β - Q *ᵥ (P *ᵥ β + b)) ⬝ᵥ (β - Q *ᵥ (P *ᵥ β + b)) =
      (P *ᵥ β) ⬝ᵥ (K *ᵥ (P *ᵥ β)) +
        (β - Q *ᵥ (P *ᵥ β)) ⬝ᵥ (β - Q *ᵥ (P *ᵥ β)) + b ⬝ᵥ (A *ᵥ b) := by
  obtain ⟨a, ha⟩ : ∃ a, a = P *ᵥ β := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = β - Q *ᵥ a := ⟨_, rfl⟩
  rw [← ha, ← hr]
  have hK : Kᵀ = K := by
    have h : K = A - Qᵀ * Q := by rw [hA, add_sub_cancel_right]
    rw [h, Matrix.transpose_sub, hAs, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h1 : a ⬝ᵥ (K *ᵥ b) = b ⬝ᵥ (K *ᵥ a) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK, dotProduct_comm]
  have h2 : (Q *ᵥ b) ⬝ᵥ r = b ⬝ᵥ (Qᵀ *ᵥ r) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have h3 : (Q *ᵥ b) ⬝ᵥ (Q *ᵥ b) = b ⬝ᵥ ((Qᵀ * Q) *ᵥ b) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec b Qᵀ, Matrix.vecMul_transpose]
  have h4 : K *ᵥ a = Qᵀ *ᵥ r := by
    have h5 : A *ᵥ a = Qᵀ *ᵥ β := by rw [ha, Matrix.mulVec_mulVec, hAP]
    rw [hA, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at h5
    rw [hr, Matrix.mulVec_sub, ← h5, add_sub_cancel_right]
  have h6 : β - Q *ᵥ (a + b) = r - Q *ᵥ b := by
    rw [hr, Matrix.mulVec_add]
    abel
  have h7 : (r - Q *ᵥ b) ⬝ᵥ (r - Q *ᵥ b) =
      r ⬝ᵥ r - 2 * (b ⬝ᵥ (Qᵀ *ᵥ r)) + b ⬝ᵥ ((Qᵀ * Q) *ᵥ b) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm r (Q *ᵥ b), h2, h3]
    ring
  have h8 : (a + b) ⬝ᵥ (K *ᵥ (a + b)) =
      a ⬝ᵥ (K *ᵥ a) + 2 * (b ⬝ᵥ (K *ᵥ a)) + b ⬝ᵥ (K *ᵥ b) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h1]
    ring
  have h9 : b ⬝ᵥ (A *ᵥ b) = b ⬝ᵥ (K *ᵥ b) + b ⬝ᵥ ((Qᵀ * Q) *ᵥ b) := by
    rw [hA, Matrix.add_mulVec, dotProduct_add]
  rw [h6, h7, h8, h9, h4]
  ring

variable {g : Grid} {d : ℕ}

theorem stiffness_form (D : ConditionalData g d) (y : g.X × Fin d → ℝ) :
    y ⬝ᵥ (D.stiffness *ᵥ y) =
      ∑ k, (fun x => y (x, k)) ⬝ᵥ (g.A D.φ D.incoming.K *ᵥ fun x => y (x, k)) := by
  have h (x : g.X) (k : Fin d) : (D.stiffness *ᵥ y) (x, k) =
      (g.A D.φ D.incoming.K *ᵥ fun x' => y (x', k)) x := by
    change ∑ q : g.X × Fin d, D.stiffness (x, k) q * y q = ∑ x', g.A D.φ D.incoming.K x x' *
      y (x', k)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp [ConditionalData.stiffness, ite_mul]
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by rw [h]

variable {D : ConditionalData g d} (h : StepData D)
include h

/-- The quadratic term of the pole chart potential, component by component. -/
theorem taylorTerm_two_coords (v : g.Y → Amb d) (z : g.X × Fin d → ℝ) :
    taylorTerm (chartPot D) 2 (v, z) =
      (∑ k, ((fun x => z (x, k)) ⬝ᵥ (D.incoming.K *ᵥ fun x => z (x, k)) +
        ((fun y => v y k) - g.Q D.φ *ᵥ fun x => z (x, k)) ⬝ᵥ
          ((fun y => v y k) - g.Q D.φ *ᵥ fun x => z (x, k)))) / 2 := by
  have h1 : (∑ x, ∑ x', D.incoming.K x x' *
        inner ℝ (fieldEquiv g.X d z x) (fieldEquiv g.X d z x')) =
      ∑ k, (fun x => z (x, k)) ⬝ᵥ (D.incoming.K *ᵥ fun x => z (x, k)) := by
    have h2 (x x' : g.X) : inner ℝ (fieldEquiv g.X d z x) (fieldEquiv g.X d z x') =
        ∑ k, z (x, k) * z (x', k) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm (z (x', k)) (z (x, k))
    simp only [h2, dotProduct, Matrix.mulVec, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun k _ => by ring
  have h3 : (∑ y, ‖v y - ∑ x, g.Q D.φ y x • fieldEquiv g.X d z x‖^2) =
      ∑ k, ((fun y => v y k) - g.Q D.φ *ᵥ fun x => z (x, k)) ⬝ᵥ
        ((fun y => v y k) - g.Q D.φ *ᵥ fun x => z (x, k)) := by
    unfold dotProduct
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h4 : (v y - ∑ x, g.Q D.φ y x • fieldEquiv g.X d z x) k =
        v y k - ∑ x, g.Q D.φ y x * z (x, k) := by
      rw [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    rw [Real.norm_eq_abs, sq_abs, h4, sq]
    rfl
  rw [taylorTerm_two_chartPot D h.τpos h.smooth h.rot h.qsum, taylorTerm_two_poleEnergyAt h]
  change _ / 2 + (∑ y, ‖v y - ∑ x, g.Q D.φ y x • fieldEquiv g.X d z x‖^2) / 2 = _
  rw [h1, h3, ← add_div, ← Finset.sum_add_distrib]

/-- At the predicted field the fluctuation enters the quadratic term through the precision. -/
theorem taylorTerm_two_shift (v : g.Y → Amb d) (y : g.X × Fin d → ℝ) :
    taylorTerm (chartPot D) 2 (v, shiftW D v + y) =
      (y ⬝ᵥ (D.stiffness *ᵥ y)) / 2 + taylorTerm (chartPot D) 2 (v, shiftW D v) := by
  obtain ⟨c, B, a, hP⟩ := h.precision
  have hw (k : Fin d) : (fun x => shiftW D v (x, k)) =
      g.P D.φ D.incoming.K *ᵥ fun Y => v Y k := by
    funext x
    change (∑ Y, g.P D.φ D.incoming.K x Y • v Y) k = ∑ Y, g.P D.φ D.incoming.K x Y * v Y k
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have hadd (k : Fin d) : (fun x => (shiftW D v + y) (x, k)) =
      (g.P D.φ D.incoming.K *ᵥ fun Y => v Y k) + fun x => y (x, k) := by
    rw [← hw]
    rfl
  rw [taylorTerm_two_coords h, taylorTerm_two_coords h, stiffness_form, ← add_div,
    ← Finset.sum_add_distrib]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun k _ => ?_)
  rw [hadd, hw, add_comm ((fun x => y (x, k)) ⬝ᵥ _)]
  exact shift_quadratic D.incoming.K (g.A D.φ D.incoming.K) (g.Q D.φ) (g.P D.φ D.incoming.K)
    rfl hP.1 hP.2.2.2.1 _ _

end SigmaModel.RegularJetEstimate
