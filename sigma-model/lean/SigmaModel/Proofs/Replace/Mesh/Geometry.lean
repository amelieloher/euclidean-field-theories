module

public import SigmaModel.Statements.Replace.Filling
public import SigmaModel.Proofs.Replace.Mesh.Compatibility
public import SigmaModel.Proofs.Replace.Mesh.LayerCount

/-! The certified dyadic square mesh, P2:L1385–1387 and P2:L1393–1396. -/

public section

namespace SigmaModel.Replace.MeshProof

open Finset

private theorem cell_subset_outer {N : ℕ} {c : MeshCell} (hc : LayerCell N c) :
    c.sites ⊆ (⟨0,N⟩ : MeshCell).sites := by
  intro x hx
  rw [mem_cell] at hx ⊢
  have hb := hc.bounds
  change 0 ≤ X x ∧ X x ≤ 0+(N : ℤ) ∧ 0 ≤ Y x ∧ Y x ≤ 0+(N : ℤ)
  omega

private theorem boundary_site_covered {N : ℕ} {c : MeshCell} (hc : LayerCell N c)
    {x : Site 0 0} (hx : x ∈ c.boundary) :
    ∃ s ∈ cellSegments N c, x ∈ s.sites := by
  obtain ⟨hsite,hbd⟩ := (mem_boundary hc.pos).mp hx
  have hcover (i : Fin 2) (b : Bool) (h : across i x = faceLevel c i b) :
      ∃ s ∈ cellSegments N c, x ∈ s.sites := by
    have hxy := (mem_cell_axes i).mp hsite
    obtain ⟨s,hs,hx⟩ := face_cover_site hc hxy.1 hxy.2.1 h
    exact ⟨s,face_mem_cellSegments hs,hx⟩
  rcases hbd with h | h | h | h
  · exact hcover 1 false (by simpa [across,faceLevel] using h)
  · exact hcover 1 true (by simpa [across,faceLevel] using h)
  · exact hcover 0 false (by simpa [across,faceLevel] using h)
  · exact hcover 0 true (by simpa [across,faceLevel] using h)

private theorem boundary_bond_covered {N : ℕ} {c : MeshCell} (hc : LayerCell N c)
    {e : Bond 0} (he : e ∈ insideBonds c.boundary) :
    ∃ s ∈ cellSegments N c, e ∈ s.bonds := by
  obtain ⟨h₁,h₂⟩ := mem_inside_bonds.mp he
  obtain ⟨hx₁,hx₂⟩ := (mem_boundary_axes e.2 hc.pos).mp h₁
  obtain ⟨hy₁,hy₂⟩ := (mem_boundary_axes e.2 hc.pos).mp h₂
  rw [mem_cell_axes e.2] at hx₁ hy₁
  have hd : along e.2 e.tip = along e.2 e.1+1 ∧ across e.2 e.tip = across e.2 e.1 := by
    simpa only [Bond.tip,one_nsmul,Nat.cast_one] using walk_coords e.2 e.1 1
  have hpos := hc.pos
  have hlevel : across e.2 e.1 = across e.2 c.origin ∨
      across e.2 e.1 = across e.2 c.origin+(c.side : ℤ) := by omega
  obtain ⟨b,hb⟩ : ∃ b : Bool, across e.2 e.1 = faceLevel c e.2 b := by
    rcases hlevel with h | h
    · exact ⟨false,by simpa [faceLevel] using h⟩
    · exact ⟨true,by simpa [faceLevel] using h⟩
  obtain ⟨s,hs,he'⟩ := face_cover_bond hc hx₁.1 (by omega) hb
  exact ⟨s,face_mem_cellSegments hs,he'⟩

private theorem layer_count_real (N h : ℕ) (hh : 0 < h) :
    (((layerCells N).filter fun c => c.side = h).card : ℝ) ≤ 16*N/h := by
  have hc := layer_count N h hh
  have hc' : (((layerCells N).filter fun c => c.side = h).card : ℝ) ≤
      16*((N/h : ℕ) : ℝ) := by exact_mod_cast hc
  have hd : ((N/h : ℕ) : ℝ)*(h : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N h
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < h)]
  calc
    _ ≤ (16*((N/h : ℕ) : ℝ))*(h : ℝ) :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 16*(((N/h : ℕ) : ℝ)*(h : ℝ)) := by ring
    _ ≤ 16*N := by linarith

private theorem geometry (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : Mesh (2^k), G.ValidGeometry 16 := by
  let N : ℕ := 2^k
  let G : Mesh N := ⟨layerCells N,cellSegments N,id,fun _ => ∅⟩
  refine ⟨G,?_⟩
  unfold Mesh.ValidGeometry
  dsimp only [G]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro c hc
    have h := mem_layerCells.mp hc
    exact ⟨cell_subset_outer h,h.power,h.side_le,cellSegments_card _ _,
      fun y hy => layerCell_near h hy⟩
  · intro e he
    exact layer_cover_bond hk he
  · intro c hc d hd hne y hy
    obtain ⟨hyc,hyd⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨distinct_cells_boundary (mem_layerCells.mp hc)
      (mem_layerCells.mp hd) hne hyc hyd,
      distinct_cells_boundary (mem_layerCells.mp hd) (mem_layerCells.mp hc)
        (Ne.symm hne) hyd hyc⟩
  · intro c hc s hs
    have h := mem_layerCells.mp hc
    have hd := segment_data h hs
    exact ⟨hd.pos,hd.long,hd.short,hd.sub_boundary h⟩
  · intro c hc e he
    exact boundary_bond_covered (mem_layerCells.mp hc) he
  · intro c hc y hy
    exact boundary_site_covered (mem_layerCells.mp hc) hy
  · intro c hc d hd s hs t ht hne y hy
    obtain ⟨hyc,hyd⟩ := mem_inter.mp hy
    have h₁ := mem_layerCells.mp hc
    have h₂ := mem_layerCells.mp hd
    exact segments_meet h₁ h₂ (segment_data h₁ hs) (segment_data h₂ ht) hne hyc hyd
  · intro c hc s hs y hy
    obtain ⟨hyc,hyb⟩ := mem_inter.mp hy
    have h := mem_layerCells.mp hc
    exact segment_outer_endpoint h (segment_data h hs) hyc hyb
  · exact layer_count_real N

end SigmaModel.Replace.MeshProof

namespace SigmaModel

theorem CompactReplaceMeshGeometry.proof : CompactReplaceMeshGeometry.Stmt := by
  exact ⟨16,by norm_num,Replace.MeshProof.geometry⟩

end SigmaModel
