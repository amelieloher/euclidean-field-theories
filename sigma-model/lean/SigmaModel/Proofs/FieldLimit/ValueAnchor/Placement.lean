module

public import SigmaModel.Proofs.FieldLimit.Patch.Geometry

/-! A common ancestor for the two-cell tests of L7906 and L7954. -/

public section

namespace SigmaModel.FieldValueAnchor

/-- The same planar translation fits all the localized cells into one ancestor.
The cell labels then have ancestor zero on every compatible period. -/
theorem centered_cells {L k d : ℕ} {m : ℝ} (hm : 2 ≤ m)
    (hsize : 100*m^2 ≤ (L : ℝ)^d) :
    ∃ o : Lattice, ∀ z : Lattice, Bg.latticeRadius z ≤ 4*m^2 →
      (∀ i, 0 ≤ (o+z) i ∧ (o+z) i < (L : ℤ)^d) ∧
      square (fieldCorner 0 0 (L^k) (o+z)) (L^k) ⊆
        square 0 (L^(k+d)) := by
  let Q := L^d
  let o : Lattice := fun _ => (Q/2 : ℕ)
  have hQ : 100*m^2 ≤ (Q : ℝ) := by exact_mod_cast hsize
  have hQ100 : 100 ≤ Q := by
    exact_mod_cast (show (100 : ℝ) ≤ Q by nlinarith)
  refine ⟨o, fun z hz => ?_⟩
  have hcoords (i : Fin 2) : 0 ≤ (o+z) i ∧ (o+z) i < (L : ℤ)^d := by
    have hzi := abs_le.mp ((Bg.GreenBounds.abs_coord_le_latticeRadius z i).trans hz)
    have hlo : -(Q : ℤ) ≤ 4*z i := by
      exact_mod_cast (show -(Q : ℝ) ≤ 4*(z i : ℝ) by linarith [sq_nonneg m])
    have hhi : 4*z i ≤ (Q : ℤ) := by
      exact_mod_cast (show 4*(z i : ℝ) ≤ (Q : ℝ) by linarith [sq_nonneg m])
    change 0 ≤ (↑(Q / 2) : ℤ) + z i ∧ (↑(Q / 2) : ℤ) + z i < (L : ℤ)^d
    have hcast : (Q : ℤ) = (L : ℤ)^d := by simp [Q]
    rw [← hcast]
    omega
  refine ⟨hcoords, ?_⟩
  rw [pow_add, show (0 : Site 0 0) = fieldCorner 0 0 (L^k * L^d) 0 by
    ext <;> simp [fieldCorner, Bg.reduceSite]]
  apply FieldPatch.cell_subset
  intro i
  simpa using hcoords i

end SigmaModel.FieldValueAnchor
