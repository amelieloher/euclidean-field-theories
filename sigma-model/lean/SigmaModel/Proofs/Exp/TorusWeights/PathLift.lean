module

public import SigmaModel.Proofs.Exp.TorusWeights.FactorsLocal
public import SigmaModel.Proofs.Exp.TailTerms.Geometry
public import SigmaModel.Proofs.Exp.PolynomialTerms.Graph

/-! The retained paths lift before the tail and polynomial grouping (paper L1471, L1752, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image (projLabel X.T X.T'))

include h

/-- A lifted fine path inside the projected region remains in the region of the plane. -/
theorem RegionLift.connected_fine_subset {Q : Finset Lattice} (hc : Periods.plane.Connected Q)
    {a : Lattice} (ha : a ∈ Y.sites P) (haQ : a ∈ Q)
    (hQ : Q.image X.T.proj ⊆ X.sites P') : Q ⊆ Y.sites P := by
  have hstep {x y : Lattice} (hx : x ∈ Y.sites P) (hy : y ∈ Y.sites P) (i : Fin 2)
      (he : X.T.proj (x + unitStep i) = X.T.proj y) : x + unitStep i = y := by
    change x ∈ sitesOf Y.g Y.T Y.T' P at hx
    change y ∈ sitesOf Y.g Y.T Y.T' P at hy
    rw [h.geometry.grid_eq] at hx hy
    rw [h.folded.plane.1, h.folded.plane.2] at hx hy
    exact h.patch.fine_neighbour hx hy i he
  intro x hx
  have hreach := hc a haQ x hx
  clear hx
  induction hreach with
  | refl => exact ha
  | tail hpath hlast ih =>
    obtain ⟨b, hb, hproj⟩ := Finset.mem_image.mp
      (h.sites_image.symm ▸ hQ (Finset.mem_image_of_mem _ hlast.1))
    obtain ⟨i, hi | hi⟩ := hlast.2
    · change _ = _ + unitStep i at hi
      have he := hstep ih hb i (by rw [← hi]; exact hproj.symm)
      exact hi.symm ▸ (he.symm ▸ hb)
    · change _ = _ + unitStep i at hi
      have he := hstep hb ih i (by rw [map_add, hproj, ← map_add, ← hi])
      have he' : b = _ := add_right_cancel (he.trans hi)
      exact he' ▸ hb

/-- The raw coarse key is projected by projecting each parent. -/
theorem RegionLift.blocks_image (Q : Finset Lattice) :
    blocksOf X.g X.T X.T' (Q.image X.T.proj) =
      (blocksOf Y.g Y.T Y.T' Q).image X.T'.proj := by
  ext o
  simp only [blocksOf, Finset.mem_image]
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, hx⟩
    exact ⟨Y.T.blockOf Y.g Y.T' a, ⟨a, ha, rfl⟩, (h.parent_index_eq a).symm.trans hx⟩
  · rintro ⟨x, ⟨a, ha, rfl⟩, hx⟩
    exact ⟨X.T.proj a, ⟨a, ha, rfl⟩, (h.parent_index_eq a).trans hx⟩

/-- The blocks met by an anchored fine path cannot match a short plane key by winding
around a period. -/
theorem RegionLift.fine_key_iff {Q B : Finset Lattice} (hB : B ⊆ P)
    (hc : Periods.plane.Connected Q) {a : Lattice}
    (ha : a ∈ Y.sites P) (haQ : a ∈ Q) :
    blocksOf X.g X.T X.T' (Q.image X.T.proj) = B.image X.T'.proj ↔
      blocksOf Y.g Y.T Y.T' Q = B := by
  constructor
  · intro he
    have hQ : Q.image X.T.proj ⊆ X.sites P' := by
      intro x hx
      apply (Tools.step_mem_sites_iff X h.patch.grid h.patch.coarse P' x).mpr
      rw [h.region_image]
      apply Finset.image_subset_image hB
      rw [← he]
      exact Finset.mem_image_of_mem _ hx
    have hSub := h.connected_fine_subset hc ha haQ hQ
    have hblock : blocksOf Y.g Y.T Y.T' Q ⊆ P := by
      intro o ho
      simp only [blocksOf, Finset.mem_image] at ho
      obtain ⟨x,hx,rfl⟩ := ho
      exact h.in_parent (hSub hx)
    rw [h.blocks_image] at he
    exact TorusGeometry.image_inj h.patch.coarse_inj hblock hB he
  · intro he
    rw [h.blocks_image, he]

/-- The corresponding statement for a path in the coarse grid. -/
theorem RegionLift.coarse_key_iff {Q B : Finset Lattice} (hB : B ⊆ P)
    (hc : Periods.plane.Connected Q) {a : Lattice} (ha : a ∈ P) (haQ : a ∈ Q) :
    Q.image X.T'.proj = B.image X.T'.proj ↔ Q = B := by
  constructor
  · intro he
    have hSub := TorusGeometry.connected_subset h.patch.positive h.patch.long
      h.patch.small hc ha haQ (he.symm ▸ Finset.image_subset_image hB)
    exact TorusGeometry.image_inj h.patch.coarse_inj hSub hB he
  · intro he
    rw [he]

end SigmaModel.TorusWeightsProof
