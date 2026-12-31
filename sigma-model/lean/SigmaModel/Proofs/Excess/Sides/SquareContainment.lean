module

public import SigmaModel.Defs.Plane

/-! Every finite plane test embeds into a square, as needed at L7307. -/

public section

namespace SigmaModel.CountSidesLimit

/-- A finite set of plane sites lies in an integer square. -/
theorem finite_subset_square (A : Finset (Site 0 0)) :
    ∃ (o : Site 0 0) (s : ℕ), A ⊆ square o s := by
  let M := A.sup (fun x => max (coordInt x.1).natAbs (coordInt x.2).natAbs)
  refine ⟨(-(M : ℤ), -(M : ℤ)), 2 * M + 1, fun x hx => ?_⟩
  have hM : max (coordInt x.1).natAbs (coordInt x.2).natAbs ≤ M :=
    Finset.le_sup (f := fun y => max (coordInt y.1).natAbs (coordInt y.2).natAbs) hx
  have h₁ : (coordInt x.1).natAbs ≤ M := (le_max_left _ _).trans hM
  have h₂ : (coordInt x.2).natAbs ≤ M := (le_max_right _ _).trans hM
  let i := (coordInt x.1 + (M : ℤ)).toNat
  let j := (coordInt x.2 + (M : ℤ)).toNat
  have hi : (i : ℤ) = coordInt x.1 + M := Int.toNat_of_nonneg (by omega)
  have hj : (j : ℤ) = coordInt x.2 + M := Int.toNat_of_nonneg (by omega)
  refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
  apply Prod.ext
  · change -(M : ℤ) + (i : ℤ) = coordInt x.1
    omega
  · change -(M : ℤ) + (j : ℤ) = coordInt x.2
    omega

end SigmaModel.CountSidesLimit
