module

public import SigmaModel.Proofs.Exp.BondTerms.OtherLinear

/-!
# Finite index sets of rows for the regional energy (L1407)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

variable {I J : Type}

@[expose] def rowSet (S : Finset I) : Finset (Fin 2 × I) := Finset.univ ×ˢ S

@[expose] def rowSetEquiv (S : Finset I) : (Fin 2 × ↥S) ≃ ↥(rowSet S) where
  toFun r := ⟨(r.1, r.2.val), Finset.mem_product.mpr ⟨Finset.mem_univ _, r.2.property⟩⟩
  invFun r := (r.val.1, ⟨r.val.2, (Finset.mem_product.mp r.property).2⟩)
  left_inv r := by cases r; rfl
  right_inv r := by cases r; rfl

theorem rowSetEquiv_val (S : Finset I) (r : Fin 2 × ↥S) :
    (rowSetEquiv S r).val = (r.1, r.2.val) := rfl

@[expose] def sumRowEquiv (S : Finset I) (B : Finset J) :
    (Fin 2 × ↥S) ⊕ ↥B ≃ ↥((rowSet S).disjSum B) where
  toFun r := match r with
    | Sum.inl r => ⟨Sum.inl (r.1, r.2.val), Finset.inl_mem_disjSum.mpr
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, r.2.property⟩)⟩
    | Sum.inr Y => ⟨Sum.inr Y.val, Finset.inr_mem_disjSum.mpr Y.property⟩
  invFun r := match h : r.val with
    | Sum.inl r' => Sum.inl (r'.1, ⟨r'.2,
        (Finset.mem_product.mp (Finset.inl_mem_disjSum.mp
          (h ▸ r.property))).2⟩)
    | Sum.inr Y => Sum.inr ⟨Y, Finset.inr_mem_disjSum.mp (h ▸ r.property)⟩
  left_inv r := by cases r <;> rfl
  right_inv r := by rcases r with ⟨r, hr⟩; cases r <;> rfl

theorem sumRowEquiv_val (S : Finset I) (B : Finset J) (r : (Fin 2 × ↥S) ⊕ ↥B) :
    (sumRowEquiv S B r).val = Sum.map (fun r => (r.1, r.2.val)) Subtype.val r := by
  cases r <;> rfl

end SigmaModel.BondTerms
