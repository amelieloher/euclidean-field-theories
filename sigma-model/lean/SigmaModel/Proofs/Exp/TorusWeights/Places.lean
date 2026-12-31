module

public import SigmaModel.Proofs.Exp.TorusWeights.Patch
public import SigmaModel.Proofs.Exp.TorusWeights.Guard

/-! Transport of mark tests on a common small support (L1501–L1505, L2112). -/

public section

open scoped Classical Matrix

namespace SigmaModel.TorusWeightsProof

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {T : Periods G} {U : Periods G'} {g : StepGrid}

theorem plane_place_eq (a b : Lattice) :
    Periods.plane.placeDist a b = placeDist a b := by
  obtain ⟨z, hz, he⟩ := Tools.place_attained Periods.plane a b
  change z = 0 at hz
  simpa [hz, placeDist] using he.symm

theorem plane_coarse (g : StepGrid) : Periods.IsCoarse g Periods.plane Periods.plane := by
  intro x
  change x = 0 ↔ ∃ Y, Y = 0 ∧ x = g.mat *ᵥ Y
  simp

/-- The doubled place of a projected mark gives the original distance to each place. -/
theorem mark_place_project (hc : T.IsCoarse g U) (k : Mark Lattice Lattice) (a : Lattice) :
    T.placeDist a (markPlace g T U (projMark T U k)) =
      T.placeDist a (markPlace g Periods.plane Periods.plane k) := by
  rw [Tools.placeDist_symm T a _, Tools.placeDist_symm T a _]
  rcases k with ⟨x, i⟩ | Y | ⟨x, i⟩
  · simpa [projMark, markPlace, Periods.plane, Periods.projEdge, Periods.bondPlace] using
      Tools.bond_place_project T x i a
  · simpa [projMark, markPlace, Periods.plane] using Tools.block_place_project hc Y a
  · simpa [projMark, markPlace, Periods.plane, Periods.projEdge] using
      Tools.coarse_place_project hc x a i

variable {P : Finset Lattice} {w : ℝ} (h : CommonPatch g T U P w)

include h

/-- Each pair of places within a bounded offset of patch centres obeys a uniform diameter bound. -/
theorem CommonPatch.place_diameter {a b Y Z : Lattice}
    (hY : Y ∈ P) (hZ : Z ∈ P)
    (ha : placeDist a (g.blockPlace Y) ≤ 2 * g.side)
    (hb : placeDist b (g.blockPlace Z) ≤ 2 * g.side) :
    placeDist a b ≤ (g.side : ℝ) * (w / 2 + 4) := by
  obtain ⟨c, hc⟩ := h.small
  have hd := ObsLoads.euclNorm_add_le (Z - c) (-(Y - c))
  rw [ObsLoads.euclNorm_neg, show Z - c + -(Y - c) = Z - Y by abel] at hd
  have hd' : euclNorm (Z - Y) ≤ w / 2 := by linarith [hc Y hY, hc Z hZ]
  have hblock := Tools.block_place_dist h.grid Periods.plane Periods.plane
    (plane_coarse g) Y Z
  change Periods.plane.placeDist (g.blockPlace Y) (g.blockPlace Z) = _ at hblock
  rw [ExpReferenceWindows.plane_dist] at hblock
  simp only [← plane_place_eq] at ha hb ⊢
  have h₁ := Tools.placeDist_triangle Periods.plane a (g.blockPlace Y) (g.blockPlace Z)
  have h₂ := Tools.placeDist_triangle Periods.plane a (g.blockPlace Z) b
  rw [Tools.placeDist_symm Periods.plane (g.blockPlace Z) b] at h₂
  have hh := mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) g.side)
  linarith

/-- The offset bound guarantees that nearby-place tests cannot wrap through a period. -/
theorem CommonPatch.place_iff {a b Y Z : Lattice} {ρ : ℝ}
    (hY : Y ∈ P) (hZ : Z ∈ P)
    (ha : placeDist a (g.blockPlace Y) ≤ 2 * g.side)
    (hb : placeDist b (g.blockPlace Z) ≤ 2 * g.side)
    (hsize : (g.side : ℝ) * (w / 2 - 4) > ρ) :
    T.placeDist a b ≤ ρ ↔ Periods.plane.placeDist a b ≤ ρ := by
  apply place_test_iff T (ExpReferenceWindows.long_fine h.grid h.coarse h.long)
  have hd := h.place_diameter hY hZ ha hb
  linarith

omit h in
/-- A mark is referred to the parent of its base point. -/
@[expose] def markParent (g : StepGrid) : Mark Lattice Lattice → Lattice :=
  Sum.elim (fun e => g.index e.1) (Sum.elim id Prod.fst)

omit h in
theorem mark_near_parent (hg : g.IsLawful) (k : Mark Lattice Lattice) :
    placeDist (markPlace g Periods.plane Periods.plane k)
      (g.blockPlace (markParent g k)) ≤ 2 * g.side := by
  rw [← plane_place_eq]
  have hs : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  rcases k with ⟨x, i⟩ | Y | ⟨x, i⟩
  · have h₁ := Tools.bond_place_near_base Periods.plane (x, i)
    have h₂ := Tools.place_near_parent hg Periods.plane Periods.plane (plane_coarse g) x
    have ht := Tools.placeDist_triangle Periods.plane (edgePlace (x, i)) (2 • x)
      (g.blockPlace (g.index x))
    change Periods.plane.placeDist (edgePlace (x, i)) (2 • x) ≤ 1 / 2 at h₁
    change Periods.plane.placeDist (2 • x) (g.blockPlace (g.index x)) ≤ g.side at h₂
    change Periods.plane.placeDist (edgePlace (x, i)) (g.blockPlace (g.index x)) ≤ _
    linarith
  · exact (Tools.placeDist_self Periods.plane (g.blockPlace Y)).le.trans (by positivity)
  · exact (Tools.coarse_base_bound hg Periods.plane Periods.plane (x, i)).trans (by linarith)

/-- Every mark test inside a sufficiently small patch lifts to the same test on the plane. -/
theorem CommonPatch.near_iff (m : Finset (Mark Lattice Lattice))
    (hm : ∀ k ∈ m, markParent g k ∈ P) {a Y : Lattice} {ρ : ℝ}
    (hY : Y ∈ P) (ha : placeDist a (g.blockPlace Y) ≤ 2 * g.side)
    (hsize : (g.side : ℝ) * (w / 2 - 4) > ρ) :
    IsNear g T U (m.image (projMark T U)) ρ a ↔
      IsNear g Periods.plane Periods.plane m ρ a := by
  constructor
  · rintro ⟨k, hk, hd⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    rw [mark_place_project h.coarse] at hd
    exact ⟨j, hj, (h.place_iff hY (hm j hj) ha (mark_near_parent h.grid j) hsize).mp hd⟩
  · rintro ⟨j, hj, hd⟩
    refine ⟨projMark T U j, Finset.mem_image_of_mem _ hj, ?_⟩
    rw [mark_place_project h.coarse]
    exact (h.place_iff hY (hm j hj) ha (mark_near_parent h.grid j) hsize).mpr hd

end SigmaModel.TorusWeightsProof
