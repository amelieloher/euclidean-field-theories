module

public import SigmaModel.Proofs.Lift.SourceExpansion.Quadratic
public import SigmaModel.Proofs.Lift.SourceExpansion.Normal

/-!
# Joint quadratic source and normal equations (L4028–L4032)

The block precision is tensored with the identity on spin components.
-/

public section

open scoped Matrix
namespace SigmaModel.LiftSource

open MvPolynomial Classical

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

abbrev JointLabel (X Y : Type) (n : ℕ) := (X × Fin n) ⊕ (Y × Fin n)

@[expose] def labelSite : JointLabel X Y n → X ⊕ Y :=
  Sum.elim (fun i => Sum.inl i.1) (fun i => Sum.inr i.1)

@[expose] def labelComponent : JointLabel X Y n → Fin n :=
  Sum.elim Prod.snd Prod.snd

@[expose] def siteLabel (s : X ⊕ Y) (j : Fin n) : JointLabel X Y n :=
  s.elim (fun x => Sum.inl (x, j)) (fun y => Sum.inr (y, j))

/-- The quadratic joint matrix of L3894. -/
@[expose] def jointQuadratic (K : Matrix X X ℝ) (Q : Matrix Y X ℝ) :
    Matrix (X ⊕ Y) (X ⊕ Y) ℝ :=
  Matrix.fromBlocks (K + Qᵀ * Q) (-Qᵀ) (-Q) 1

/-- Tensor a scalar site matrix with the identity on ambient spin coordinates. -/
@[expose] def jointTensor (H : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) :
    Matrix (JointLabel X Y n) (JointLabel X Y n) ℝ :=
  fun i j => if labelComponent i = labelComponent j then H (labelSite i) (labelSite j) else 0

omit [Fintype X] in
theorem jointQuadratic_symm (K : Matrix X X ℝ) (Q : Matrix Y X ℝ) (hK : Kᵀ = K) :
    (jointQuadratic K Q)ᵀ = jointQuadratic K Q := by
  classical
  unfold jointQuadratic
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, hK, Matrix.transpose_neg, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.transpose_one]

omit [Fintype X] [Fintype Y] in
theorem jointTensor_symm (H : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (hH : Hᵀ = H) :
    (jointTensor (n := n) H)ᵀ = jointTensor H := by
  ext i j
  have hs : H (labelSite j) (labelSite i) = H (labelSite i) (labelSite j) :=
    congrFun (congrFun hH (labelSite i)) (labelSite j)
  simp only [jointTensor, Matrix.transpose_apply, hs, eq_comm]

theorem jointTensor_mulVec (H : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (z : JointLabel X Y n → ℝ)
    (i : JointLabel X Y n) :
    (jointTensor H *ᵥ z) i = (H *ᵥ fun s => z (siteLabel s (labelComponent i))) (labelSite i) := by
  classical
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  let j := labelComponent i
  let s := labelSite i
  change (∑ x : X, ∑ k : Fin n, (if j = k then H s (Sum.inl x) else 0) *
      z (Sum.inl (x, k))) + (∑ y : Y, ∑ k : Fin n,
        (if j = k then H s (Sum.inr y) else 0) * z (Sum.inr (y, k))) =
      (∑ x : X, H s (Sum.inl x) * z (Sum.inl (x, j))) +
        ∑ y : Y, H s (Sum.inr y) * z (Sum.inr (y, j))
  simp [ite_mul]

theorem jointQuadratic_fine (K : Matrix X X ℝ) (Q : Matrix Y X ℝ) (z : X → ℝ) (w : Y → ℝ)
    (x : X) :
    (jointQuadratic K Q *ᵥ Sum.elim z w) (Sum.inl x) =
      ((K + Qᵀ * Q) *ᵥ z - Qᵀ *ᵥ w) x := by
  classical
  simp [jointQuadratic, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib,
    neg_mul, sub_eq_add_neg]

theorem jointQuadratic_coarse (K : Matrix X X ℝ) (Q : Matrix Y X ℝ) (z : X → ℝ) (w : Y → ℝ)
    (y : Y) :
    (jointQuadratic K Q *ᵥ Sum.elim z w) (Sum.inr y) = (w - Q *ᵥ z) y := by
  classical
  simp [jointQuadratic, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib,
    neg_mul, sub_eq_add_neg, Matrix.one_apply]
  ring

/-- The fine part of the singular velocity is killed by the exact normal equation. -/
theorem jointQuadratic_prediction (K : Matrix X X ℝ) (Q : Matrix Y X ℝ) (P : Matrix X Y ℝ)
    (hP : (K + Qᵀ * Q) * P = Qᵀ) (y : Y) :
    let B := Pi.single y (1 : ℝ)
    let ρ := Sum.elim (fun x => P x y) B
    (∀ x, (jointQuadratic K Q *ᵥ ρ) (Sum.inl x) = 0) := by
  classical
  intro B ρ x
  rw [jointQuadratic_fine]
  have h : (fun x => P x y) = P *ᵥ B := by
    funext x
    simp [B, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h, Matrix.mulVec_mulVec, hP, sub_self, Pi.zero_apply]

/-- The block quadratic equals the kinetic form plus the squared block defect. -/
theorem jointQuadratic_energy (K : Matrix X X ℝ) (Q : Matrix Y X ℝ)
    (z : X → ℝ) (w : Y → ℝ) :
    (∑ s, Sum.elim z w s * (jointQuadratic K Q *ᵥ Sum.elim z w) s) =
      (∑ x, z x * (K *ᵥ z) x) + ∑ y, (w y - (Q *ᵥ z) y) ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, jointQuadratic_fine, jointQuadratic_coarse,
    Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply]
  simp only [← Matrix.mulVec_mulVec, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have h (a : Y → ℝ) : (∑ x, z x * (Qᵀ *ᵥ a) x) = ∑ y, (Q *ᵥ z) y * a y := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [h (Q *ᵥ z), h w]
  calc
    _ = (∑ x, z x * (K *ᵥ z) x) +
        ∑ y, ((Q *ᵥ z) y * (Q *ᵥ z) y - (Q *ᵥ z) y * w y +
          w y * w y - w y * (Q *ᵥ z) y) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl fun y _ => by ring

/-- The singular velocity is independent of the fine coordinate array after
the normal equations, including every ambient spin component. -/
theorem singular_poly_independent (K : Matrix X X ℝ) (Q : Matrix Y X ℝ) (P : Matrix X Y ℝ)
    (hK : Kᵀ = K) (hP : (K + Qᵀ * Q) * P = Qᵀ) (Y₀ : Y) (a : Fin n → ℝ)
    (z z' : JointLabel X Y n → ℝ) (hz : ∀ i : Y × Fin n, z (Sum.inr i) = z' (Sum.inr i)) :
    let H := jointTensor (n := n) (jointQuadratic K Q)
    let v₀ : JointLabel X Y n → MvPolynomial (JointLabel X Y n) ℝ :=
      fun i => C (Sum.elim (fun x => P x Y₀) (Pi.single Y₀ (1 : ℝ)) (labelSite i) *
        a (labelComponent i))
    (direction (quadraticPoly H) v₀).eval z = (direction (quadraticPoly H) v₀).eval z' := by
  intro H v₀
  let ρ := Sum.elim (fun x => P x Y₀) (Pi.single Y₀ (1 : ℝ))
  let v : JointLabel X Y n → ℝ := fun i => ρ (labelSite i) * a (labelComponent i)
  have hH := jointTensor_symm (jointQuadratic K Q) (jointQuadratic_symm K Q hK) (n := n)
  have he (t : JointLabel X Y n → ℝ) :
      (direction (quadraticPoly H) v₀).eval t = ∑ i, t i * (H *ᵥ v) i := by
    rw [direction_eval]
    simp_rw [quadraticPoly_pderiv_eval H hH t]
    simp only [v₀, eval_C, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show H j i = H i j from congrFun (congrFun hH i) j]
    dsimp [v, ρ]
    ring
  have hzero (i : X × Fin n) : (H *ᵥ v) (Sum.inl i) = 0 := by
    rw [jointTensor_mulVec]
    have hv : (fun s => v (siteLabel s (labelComponent (Sum.inl i : JointLabel X Y n)))) =
        fun s => ρ s * a i.2 := by
      funext s
      cases s <;> rfl
    rw [hv]
    have h : ∀ s, (jointQuadratic K Q *ᵥ fun s => ρ s * a i.2) s =
        (jointQuadratic K Q *ᵥ ρ) s * a i.2 := by
      intro s
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    rw [h]
    change (jointQuadratic K Q *ᵥ ρ) (Sum.inl i.1) * a i.2 = 0
    rw [show (jointQuadratic K Q *ᵥ ρ) (Sum.inl i.1) = 0 from
      jointQuadratic_prediction K Q P hP Y₀ i.1, zero_mul]
  rw [he z, he z', Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hzero, mul_zero, Finset.sum_const_zero, zero_add, hz]

/-- The tensor model evaluates to the exact quadratic expression of L3894. -/
theorem tensorQuadratic_eval (K : Matrix X X ℝ) (Q : Matrix Y X ℝ)
    (z : X × Fin n → ℝ) (w : Y × Fin n → ℝ) :
    (quadraticPoly (jointTensor (n := n) (jointQuadratic K Q))).eval (Sum.elim z w) =
      (∑ i, z i * (Matrix.of (spinCovCoords n K) *ᵥ z) i) / 2 +
      (∑ j : Y × Fin n, (w j - ∑ x, Q j.1 x * z (x, j.2)) ^ 2) / 2 := by
  let H := jointQuadratic K Q
  let f := Sum.elim z w
  have ht :
      (∑ i, f i * (jointTensor H *ᵥ f) i) =
        ∑ j : Fin n, ∑ s : X ⊕ Y, f (siteLabel s j) * (H *ᵥ fun t => f (siteLabel t j)) s := by
    simp_rw [jointTensor_mulVec]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Y)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Fintype.sum_sum_type]
      rfl
  rw [quadraticPoly_eval]
  change (∑ i, f i * (jointTensor H *ᵥ f) i) / 2 = _
  rw [ht]
  have he (j : Fin n) : (fun s : X ⊕ Y => f (siteLabel s j)) =
      Sum.elim (fun x => z (x, j)) (fun y => w (y, j)) := by
    funext s
    cases s <;> rfl
  have hE (j : Fin n) :
      (∑ s : X ⊕ Y, f (siteLabel s j) * (H *ᵥ fun t => f (siteLabel t j)) s) =
        (∑ x, z (x, j) * (K *ᵥ fun t => z (t, j)) x) +
          ∑ y, (w (y, j) - (Q *ᵥ fun t => z (t, j)) y) ^ 2 := by
    change (∑ s : X ⊕ Y, (fun t => f (siteLabel t j)) s *
      (H *ᵥ fun t => f (siteLabel t j)) s) = _
    rw [he j]
    exact jointQuadratic_energy K Q _ _
  simp_rw [hE]
  have hK (i : X × Fin n) : (Matrix.of (spinCovCoords n K) *ᵥ z) i =
      ∑ x : X, K i.1 x * z (x, i.2) := by
    change ∑ j : X × Fin n, (if i.2 = j.2 then K i.1 j.1 else 0) * z j = _
    simp [Fintype.sum_prod_type, ite_mul]
  simp_rw [hK]
  simp only [Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X)),
    Finset.sum_comm (s := (Finset.univ : Finset Y))]
  ring

end
end SigmaModel.LiftSource


