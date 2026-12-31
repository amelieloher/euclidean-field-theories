module

public import YMFlow.M3.Proofs.Kernels.Frames

/-!
# l.kernels, helper: the algebra of the kernels `TKer`

Associativity when the double sums are finite, the adjoint of a product, additivity, and the summability conditions.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {S S' S'' S''' : Type}

/-! ## Adjoints -/

/-! ## Finite range -/

/-! ## Additivity -/

lemma MulSummable.sub_right {F : TKer N S S'} {G G' : TKer N S' S''} (h : F.MulSummable (G + G'))
    (h' : F.MulSummable G') : F.MulSummable G := fun a b s s'' α β => by
  refine ((h a b s s'' α β).sub (h' a b s s'' α β)).congr fun s' => ?_
  show (F a s s' * (G b s' s'' + G' b s' s'')) α β - _ = _
  rw [mul_add, Matrix.add_apply, add_sub_cancel_right]

end YMFlow.M3.Proofs.Kernels
