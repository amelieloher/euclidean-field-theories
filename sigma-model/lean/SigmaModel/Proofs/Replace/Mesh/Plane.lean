module

public import SigmaModel.Defs.Replace.Mesh

/-! Plane square and segment coordinates for the replacement mesh, P2:L1385–1393. -/

public section

namespace SigmaModel.Replace.MeshProof

abbrev X (x : Site 0 0) : ℤ  := x.1
abbrev Y (x : Site 0 0) : ℤ  := x.2

theorem mem_square_plane {a x : Site 0 0} {n : ℕ} :
    x ∈ square a n ↔
      X a ≤ X x ∧ X x < X a + (n : ℤ) ∧
      Y a ≤ Y x ∧ Y x < Y a + (n : ℤ) := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i,j,⟨hi,hj⟩,rfl⟩
    change X a ≤ X a + (i : ℤ) ∧ X a + (i : ℤ) < X a + n ∧
      Y a ≤ Y a + (j : ℤ) ∧ Y a + (j : ℤ) < Y a + n
    omega
  · intro h
    let i := (X x - X a : ℤ).toNat
    let j := (Y x - Y a : ℤ).toNat
    have hi : (i : ℤ) = X x - X a := Int.toNat_of_nonneg (by omega)
    have hj : (j : ℤ) = Y x - Y a := Int.toNat_of_nonneg (by omega)
    refine ⟨i,j,⟨by omega,by omega⟩,Prod.ext ?_ ?_⟩
    · change X a + (i : ℤ) = X x
      omega
    · change Y a + (j : ℤ) = Y x
      omega

theorem mem_cell {c : MeshCell} {x : Site 0 0} :
    x ∈ c.sites ↔ X c.origin ≤ X x ∧ X x ≤ X c.origin + (c.side : ℤ) ∧
      Y c.origin ≤ Y x ∧ Y x ≤ Y c.origin + (c.side : ℤ) := by
  rw [MeshCell.sites, mem_square_plane]
  push_cast
  omega

theorem mem_boundary {c : MeshCell} {x : Site 0 0} (hc : 0 < c.side) :
    x ∈ c.boundary ↔ x ∈ c.sites ∧
      (X x = X c.origin ∨ X x = X c.origin + (c.side : ℤ) ∨
       Y x = Y c.origin ∨ Y x = Y c.origin + (c.side : ℤ)) := by
  rw [MeshCell.boundary, Finset.mem_sdiff, mem_square_plane, mem_cell]
  have h : ((c.side - 1 : ℕ) : ℤ) = (c.side : ℤ) - 1 := by omega
  rw [h]
  change (X c.origin ≤ X x ∧ X x ≤ X c.origin + (c.side : ℤ) ∧
      Y c.origin ≤ Y x ∧ Y x ≤ Y c.origin + (c.side : ℤ)) ∧
    ¬ (X c.origin + 1 ≤ X x ∧ X x < X c.origin + 1 + ((c.side : ℤ)-1) ∧
       Y c.origin + 1 ≤ Y x ∧ Y x < Y c.origin + 1 + ((c.side : ℤ)-1)) ↔ _
  omega

theorem mem_inside_bonds {A : Finset (Site 0 0)} {e : Bond 0} :
    e ∈ insideBonds A ↔ e.1 ∈ A ∧ e.tip ∈ A := by
  simp [insideBonds]

theorem siteDist_plane (x y : Site 0 0) :
    siteDist x y = (X x - X y : ℤ).natAbs + (Y x - Y y : ℤ).natAbs := by
  rfl

theorem tip_zero (x : Site 0 0) : Bond.tip ((x, 0) : Bond 0) = (X x+1,Y x) := by
  apply Prod.ext <;> simp [Bond.tip, step, X, Y]; rfl

theorem tip_one (x : Site 0 0) : Bond.tip ((x, 1) : Bond 0) = (X x,Y x+1) := by
  apply Prod.ext <;> simp [Bond.tip, step, X, Y]; rfl

end SigmaModel.Replace.MeshProof





