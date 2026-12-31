module

public import SigmaModel.Proofs.Lift.CopyMatrices.Fields
import SigmaModel.Proofs.Lift.CopyMatrices.Labels

/-!
# LiftProducts

Matrix composition with the level-index carry, L4138 and L4328–L4332.
-/

public section

namespace SigmaModel

open scoped Matrix

theorem LiftProducts.proof : LiftProducts.Stmt := by
  classical
  intro n X U i m l
  let k := (i + m) + l
  let h : k = i + (m + l) := Nat.add_assoc i m l
  let e := Equiv.cast (congrArg (fun j => LiftLabel (X.Grp j) n) h)
  ext x y
  obtain ⟨B, hk, hB⟩ := LiftCopyProof.exists_fields U k (Pi.single y (1 : ℝ))
  have cast_field {a b : ℕ} (hab : a = b) (z : LiftLabel (X.Grp a) n) :
      B b (cast (congrArg (fun j => LiftLabel (X.Grp j) n) hab) z) = B a z := by
    subst b
    rfl
  have hcast (z : LiftLabel (X.Grp k) n) : B (i + (m + l)) (e z) = B k z :=
    cast_field h z
  have hl : (X.liftProduct U i m * X.liftProduct U (i + m) l) *ᵥ B k = B i := by
    rw [← Matrix.mulVec_mulVec, LiftCopyProof.product_field U B hB (i + m) l le_rfl,
      LiftCopyProof.product_field U B hB i m (by omega)]
  have hr : ((X.liftProduct U i (m + l)).submatrix id e) *ᵥ B k = B i := by
    funext a
    change (∑ z, X.liftProduct U i (m + l) a (e z) * B k z) = B i a
    simp only [← hcast]
    exact (e.sum_comp (fun z => X.liftProduct U i (m + l) a z *
      B (i + (m + l)) z)).trans
      (congrFun (LiftCopyProof.product_field U B hB i (m + l) (by omega)) a)
  have he := congrFun (hl.trans hr.symm) x
  rw [hk, LiftCopyProof.matrix_basis, LiftCopyProof.matrix_basis] at he
  exact he

end SigmaModel
