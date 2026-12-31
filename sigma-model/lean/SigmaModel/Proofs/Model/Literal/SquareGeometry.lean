module

public import SigmaModel.Statements.Model.Literal

/-! SquareGeometry. Counting the offsets and separating the adjacent squares (L373, L396–L398). -/

public section

namespace SigmaModel

theorem SquareGeometry.proof : SquareGeometry.Stmt := by
  intro R ℓ _ a hℓ
  have hcast : ∀ i j : ℕ, i < R → j < R → (i : ZMod R) = (j : ZMod R) → i = j := by
    intro i j hi hj h
    have := (ZMod.natCast_eq_natCast_iff' i j R).1 h
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  constructor
  · unfold square
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, sq]
    rintro ⟨i, j⟩ hi ⟨i', j'⟩ hi' h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hi hi'
    have h' := add_left_cancel h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (hcast _ _ (by omega) (by omega) h'.1) (hcast _ _ (by omega) (by omega) h'.2)
  · intro h2
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hx'
    obtain ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ := hx
    obtain ⟨⟨i', j'⟩, ⟨hi', hj'⟩, h⟩ := hx'
    rw [add_assoc] at h
    have h' := congrArg Prod.fst (add_left_cancel h)
    simp only [Prod.mk_add_mk] at h'
    change i < ℓ at hi
    change i' < ℓ at hi'
    have heq := hcast (ℓ + i') i (by omega) (by omega) (by simpa only [Nat.cast_add] using h')
    omega

end SigmaModel
