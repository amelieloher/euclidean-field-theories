module

public import SigmaModel.Proofs.Point.Limit.Geometry
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.FieldLimit.Patch.Geometry
public import SigmaModel.Statements.Bg.Laws.Basic
public import SigmaModel.Defs.FieldLimit.Basic

/-! # Common planar patch and its two torus embeddings (L7906–L7908). -/

public section

namespace SigmaModel.FieldDriftPatchAux

open PointLimit CostTuples Bg

theorem toTorus_natPair (R i j : ℕ) :
    toTorus R ((i : ZMod 0), (j : ZMod 0)) = ((i : ZMod R), (j : ZMod R)) := by
  exact Prod.ext (Int.cast_natCast i) (Int.cast_natCast j)

/-- A planar square embeds into a period at least as large as its side. -/
theorem square_proj_inj {R s : ℕ} (a : Site 0 0) (hs : s ≤ R) :
    Set.InjOn (toTorus R) (square a s : Set (Site 0 0)) := by
  intro x hx y hy he
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  obtain ⟨k, hk, l, hl, rfl⟩ := mem_square_coords.mp hy
  have h : squareCorner (toTorus R a) i j = squareCorner (toTorus R a) k l := by
    simpa only [squareCorner, toTorus_add, toTorus_natPair] using he
  have h' := squareCorner_embedding (toTorus R a) hs
    (show (fun p : Fin s × Fin s => squareCorner (toTorus R a) p.1.val p.2.val)
        (⟨i, hi⟩, ⟨j, hj⟩) =
      (fun p : Fin s × Fin s => squareCorner (toTorus R a) p.1.val p.2.val)
        (⟨k, hk⟩, ⟨l, hl⟩) from h)
  exact congrArg (fun p : Fin s × Fin s => squareCorner a p.1.val p.2.val) h'

/-- Integer-coordinate membership in a planar square. -/
theorem plane_square_iff (a x : Site 0 0) (s : ℕ) :
    x ∈ square a s ↔
      coordInt a.1 ≤ coordInt x.1 ∧ coordInt x.1 < coordInt a.1 + s ∧
      coordInt a.2 ≤ coordInt x.2 ∧ coordInt x.2 < coordInt a.2 + s := by
  constructor
  · intro hx
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
    change coordInt a.1 ≤ coordInt a.1 + (i : ℤ) ∧
      coordInt a.1 + i < coordInt a.1 + s ∧
      coordInt a.2 ≤ coordInt a.2 + (j : ℤ) ∧
      coordInt a.2 + j < coordInt a.2 + s
    omega
  · intro hx
    let i := (coordInt x.1 - coordInt a.1).toNat
    let j := (coordInt x.2 - coordInt a.2).toNat
    refine mem_square_coords.mpr ⟨i, by dsimp [i]; omega, j, by dsimp [j]; omega, ?_⟩
    apply Prod.ext
    · change coordInt x.1 = coordInt a.1 + (i : ℤ)
      dsimp [i]; omega
    · change coordInt x.2 = coordInt a.2 + (j : ℤ)
      dsimp [j]; omega

/-- Adding a layer of width one includes every endpoint of a bond incident to
the box. -/
theorem square_collar (a : Site 0 0) (s : ℕ) :
    (square a s : Set (Site 0 0)) ∪ exteriorNeighbours (square a s) ⊆
      square (a - (1, 1)) (s + 2) := by
  intro x hx
  apply (plane_square_iff _ _ _).mpr
  rcases hx with hx | hx
  · have h := (plane_square_iff _ _ _).mp hx
    change coordInt a.1 - 1 ≤ coordInt x.1 ∧
      coordInt x.1 < coordInt a.1 - 1 + ((s + 2 : ℕ) : ℤ) ∧
      coordInt a.2 - 1 ≤ coordInt x.2 ∧
      coordInt x.2 < coordInt a.2 - 1 + ((s + 2 : ℕ) : ℤ)
    omega
  · obtain ⟨_, y, hy, i, h | h⟩ := hx
    · subst x
      have h := (plane_square_iff _ _ _).mp hy
      fin_cases i <;> change
        coordInt a.1 - 1 ≤ coordInt y.1 + _ ∧
        coordInt y.1 + _ < coordInt a.1 - 1 + ((s + 2 : ℕ) : ℤ) ∧
        coordInt a.2 - 1 ≤ coordInt y.2 + _ ∧
        coordInt y.2 + _ < coordInt a.2 - 1 + ((s + 2 : ℕ) : ℤ) <;> simp [step] <;> omega
    · have he : x = y - step 0 0 i := eq_sub_of_add_eq h.symm
      subst x
      have h := (plane_square_iff _ _ _).mp hy
      fin_cases i <;> change
        coordInt a.1 - 1 ≤ coordInt y.1 - _ ∧
        coordInt y.1 - _ < coordInt a.1 - 1 + ((s + 2 : ℕ) : ℤ) ∧
        coordInt a.2 - 1 ≤ coordInt y.2 - _ ∧
        coordInt y.2 - _ < coordInt a.2 - 1 + ((s + 2 : ℕ) : ℤ) <;> simp [step] <;> omega

theorem square_shift {s : ℕ} (a b x : Site 0 0) :
    x + b ∈ square (a + b) s ↔ x ∈ square a s := by
  rw [plane_square_iff, plane_square_iff]
  change coordInt a.1 + coordInt b.1 ≤ coordInt x.1 + coordInt b.1 ∧
    coordInt x.1 + coordInt b.1 < coordInt a.1 + coordInt b.1 + s ∧
    coordInt a.2 + coordInt b.2 ≤ coordInt x.2 + coordInt b.2 ∧
    coordInt x.2 + coordInt b.2 < coordInt a.2 + coordInt b.2 + s ↔ _
  omega

theorem fieldCorner_add (t w s : ℕ) (o z : Lattice) :
    fieldCorner t w s (o + z) = fieldCorner t w s o + fieldCorner t w s z := by
  simp [fieldCorner, Bg.reduceSite, Pi.add_apply, mul_add]

theorem toTorus_corner (R s : ℕ) (z : Lattice) :
    toTorus R (fieldCorner 0 0 s z) = fieldCorner R R s z := by
  rfl

theorem toTorus_mobSite (R s : ℕ) (a : Site 0 0) (x : MobOffset s) :
    toTorus R (mobSite a x) = mobSite (toTorus R a) x := by
  unfold mobSite
  rw [toTorus_add, toTorus_natPair]

/-- All cells of the localized field fit in the square translated back to
the field's own origin. -/
theorem translated_cells {L k J : ℕ} {m : ℝ} (o : Lattice)
    (hcells : ∀ z : Lattice, Bg.latticeRadius z ≤ 4 * m ^ 2 →
      square (fieldCorner 0 0 (L ^ k) (o + z)) (L ^ k) ⊆
        square (fieldCorner 0 0 (L ^ J / 4) (fun _ => 1)) (L ^ J / 2)) :
    ∀ z : Lattice, Bg.latticeRadius z ≤ 4 * m ^ 2 → ∀ x : MobOffset (L ^ k),
      mobSite (fieldCorner 0 0 (L ^ k) z) x ∈
        square (-fieldCorner 0 0 (L ^ k) o) (L ^ J) := by
  intro z hz x
  let b := fieldCorner 0 0 (L ^ k) o
  let y := mobSite (fieldCorner 0 0 (L ^ k) z) x
  have hy : y + b ∈ square (fieldCorner 0 0 (L ^ k) (o + z)) (L ^ k) := by
    apply mem_square_coords.mpr
    refine ⟨x.1.val, x.1.isLt, x.2.val, x.2.isLt, ?_⟩
    simp only [fieldCorner_add, y, b, mobSite, squareCorner]
    abel
  have h := (plane_square_iff _ _ _).mp (hcells z hz hy)
  have hy' : y + b ∈ square (0 : Site 0 0) (L ^ J) := by
    apply (plane_square_iff _ _ _).mpr
    have hc : fieldCorner 0 0 (L ^ J / 4) (fun _ => 1) =
        (((L ^ J / 4 : ℕ) : ZMod 0), ((L ^ J / 4 : ℕ) : ZMod 0)) := by
      simp only [fieldCorner, Bg.reduceSite, mul_one]
      rfl
    rw [hc] at h
    change ((L ^ J / 4 : ℕ) : ℤ) ≤ coordInt (y + b).1 ∧
      coordInt (y + b).1 < ((L ^ J / 4 : ℕ) : ℤ) + ((L ^ J / 2 : ℕ) : ℤ) ∧
      ((L ^ J / 4 : ℕ) : ℤ) ≤ coordInt (y + b).2 ∧
      coordInt (y + b).2 < ((L ^ J / 4 : ℕ) : ℤ) + ((L ^ J / 2 : ℕ) : ℤ) at h
    have h0 : coordInt (0 : Site 0 0).1 = 0 ∧ coordInt (0 : Site 0 0).2 = 0 := by
      exact ⟨rfl, rfl⟩
    rw [h0.1, h0.2, zero_add]
    omega
  apply (square_shift (-b) b y).mp
  simpa only [neg_add_cancel] using hy'

end SigmaModel.FieldDriftPatchAux
