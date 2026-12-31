module

public import SigmaModel.Proofs.Replace.Mesh.Segments

/-! Compatibility of mesh sides and common endpoints, P2:L1385–1387. -/

public section

namespace SigmaModel.Replace.MeshProof

open Finset

theorem SegmentData.endpoint_of_grid {N : ℕ} {c : MeshCell} {s : MeshSegment}
    (hs : SegmentData N c s) {y : Site 0 0} (hy : y ∈ s.sites)
    (hg : (s.len : ℤ) ∣ along s.dir y) : y = s.start ∨ y = s.tip := by
  rw [mem_segment_sites] at hy
  have hpos : (0 : ℤ) < (s.len : ℤ) := by exact_mod_cast hs.pos
  by_cases h : along s.dir y = along s.dir s.start+(s.len : ℤ)
  · right
    have ht := segment_tip_axes s
    exact coords_inj (i := s.dir) (by omega) (by omega)
  · left
    have hle := aligned_close hpos hg hs.base_grid (by omega)
    exact coords_inj (i := s.dir) (by omega) hy.2.2

private theorem along_of_ne {i j : Fin 2} (h : i ≠ j) (y : Site 0 0) :
    along i y = across j y := by
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp_all [along,across]

private theorem segment_eq_fields {s t : MeshSegment}
    (h₁ : s.start = t.start) (h₂ : s.dir = t.dir) (h₃ : s.len = t.len) : s = t := by
  cases s
  cases t
  cases h₁
  cases h₂
  cases h₃
  rfl

private theorem same_length_endpoint {N : ℕ} {c d : MeshCell} {s t : MeshSegment}
    (hs : SegmentData N c s) (ht : SegmentData N d t)
    (hdir : s.dir = t.dir) (hlen : s.len = t.len) (hne : s ≠ t)
    {y : Site 0 0} (hy : y ∈ s.sites) (hy' : y ∈ t.sites) :
    y = s.start ∨ y = s.tip := by
  rw [mem_segment_sites] at hy hy'
  have hpos : (0 : ℤ) < (s.len : ℤ) := by exact_mod_cast hs.pos
  have hgrid := ht.base_grid
  rw [← hdir,← hlen] at hgrid hy'
  by_cases h : along s.dir y = along s.dir s.start+(s.len : ℤ)
  · right
    have htip := segment_tip_axes s
    exact coords_inj (i := s.dir) (by omega) (by omega)
  by_cases h' : along s.dir y = along s.dir s.start
  · exact Or.inl (coords_inj h' hy.2.2)
  exfalso
  have heq := le_antisymm (aligned_close hpos hs.base_grid hgrid (by omega))
    (aligned_close hpos hgrid hs.base_grid (by omega))
  exact hne (segment_eq_fields (coords_inj heq (by omega)) hdir hlen)

private theorem perpendicular_endpoint {N : ℕ} {c d : MeshCell} {s t : MeshSegment}
    (hs : SegmentData N c s) (ht : SegmentData N d t)
    (hdir : s.dir ≠ t.dir) (hdiv : s.len ∣ d.side)
    {y : Site 0 0} (hy : y ∈ s.sites) (hy' : y ∈ t.sites) :
    y = s.start ∨ y = s.tip := by
  apply hs.endpoint_of_grid hy
  have hdiv' : (s.len : ℤ) ∣ (d.side : ℤ) := by exact_mod_cast hdiv
  rw [along_of_ne hdir, (mem_segment_sites.mp hy').2.2]
  exact hdiv'.trans ht.level_grid

private theorem comparable_same_side {N : ℕ} {c d : MeshCell} {s t : MeshSegment}
    (hs : SegmentData N c s) (ht : SegmentData N d t)
    (hside : c.side = d.side) (hne : s ≠ t)
    {y : Site 0 0} (hy : y ∈ s.sites) (hy' : y ∈ t.sites) :
    (y = s.start ∨ y = s.tip) ∧ (y = t.start ∨ y = t.tip) := by
  by_cases hdir : s.dir = t.dir
  · have ha := (mem_segment_sites.mp hy).2.2
    have hb := (mem_segment_sites.mp hy').2.2
    rw [← hdir] at hb
    have he : across s.dir s.start = across t.dir t.start := by rw [← hdir]; omega
    have hsplit := hs.split_rule
    have hsplit' := ht.split_rule
    have hl := hs.long
    have hl' := ht.long
    have hsh := hs.short
    have hsh' := ht.short
    have hdiv := hs.divides
    have hdiv' := ht.divides
    have hlen : s.len = t.len := by
      have hiff : s.len < c.side ↔ t.len < d.side := by rw [hsplit,hsplit',he,hside]
      have aux {a b : ℕ} (hp : 0 < a) (hab : a ∣ b) (hle : b ≤ 2*a)
          (hlt : a < b) : b = 2*a := by
        obtain ⟨j,hj⟩ := hab
        have h1 : 1 < j := by
          by_contra! h
          have : j=0 ∨ j=1 := by omega
          rcases this with rfl | rfl <;> simp_all
        have h2 : 2*a ≤ b := by
          rw [hj,Nat.mul_comm 2]
          exact Nat.mul_le_mul_left _ h1
        omega
      by_cases h : s.len < c.side
      · have h₁ := aux hs.pos hdiv hl h
        have h₂ := aux ht.pos hdiv' hl' (hiff.mp h)
        omega
      · have := mt hiff.mpr h
        omega
    exact ⟨same_length_endpoint hs ht hdir hlen hne hy hy',
      same_length_endpoint ht hs hdir.symm hlen.symm (Ne.symm hne) hy' hy⟩
  · exact ⟨perpendicular_endpoint hs ht hdir (hside ▸ hs.divides) hy hy',
      perpendicular_endpoint ht hs (Ne.symm hdir) (hside.symm ▸ ht.divides) hy' hy⟩

private theorem SegmentData.split_depth {N : ℕ} {c : MeshCell} {s : MeshSegment}
    (hs : SegmentData N c s) {y : Site 0 0} (hy : y ∈ s.sites)
    (hlt : s.len < c.side) :
    depth N y ≤ c.side := by
  have hlevel := (hs.split_rule.mp hlt).2
  have hy' := (mem_segment_sites.mp hy).2.2
  rw [depth_axes N s.dir]
  omega

private theorem SegmentData.full_depth_endpoint {N : ℕ} {c : MeshCell} {s : MeshSegment}
    (hc : LayerCell N c) (hs : SegmentData N c s)
    {y : Site 0 0} (hy : y ∈ s.sites) (hfull : s.len = c.side)
    (hbig : 1 < c.side) (hd : depth N y = c.side) :
    y = s.start ∨ y = s.tip := by
  rw [mem_segment_sites] at hy
  have hstart := hs.start_ge
  have hend := hs.end_le
  have hstart' : along s.dir s.start = along s.dir c.origin := by omega
  by_cases h₁ : along s.dir y = along s.dir s.start
  · exact Or.inl (coords_inj h₁ hy.2.2)
  by_cases h₂ : along s.dir y = along s.dir s.start+(s.len : ℤ)
  · have htip := segment_tip_axes s
    exact Or.inr (coords_inj (i := s.dir) (by omega) (by omega))
  exfalso
  have hclear : clearance N c = c.side := by have := hc.layer; omega
  have haxis : (c.side : ℤ) ≤ along s.dir c.origin ∧
      along s.dir c.origin+2*(c.side : ℤ) ≤ (N : ℤ) := by
    unfold clearance at hclear
    unfold along
    split <;> omega
  rw [depth_axes N s.dir] at hd
  have hf : across s.dir s.start = c.side ∨ across s.dir s.start = (N : ℤ)-c.side :=
    by omega
  have := hs.split_rule.mpr ⟨hbig,hf⟩
  omega

private theorem endpoint_grid_both {N : ℕ} {c : MeshCell} {s : MeshSegment}
    (hs : SegmentData N c s) {y : Site 0 0} (hy : y = s.start ∨ y = s.tip) :
    (s.len : ℤ) ∣ X y ∧ (s.len : ℤ) ∣ Y y := by
  have hd : (s.len : ℤ) ∣ (c.side : ℤ) := by exact_mod_cast hs.divides
  have ha : (s.len : ℤ) ∣ along s.dir y := by
    rcases hy with rfl | rfl
    · exact hs.base_grid
    · rw [(segment_tip_axes s).1]
      exact dvd_add hs.base_grid (dvd_refl _)
  have hb : (s.len : ℤ) ∣ across s.dir y := by
    rcases hy with rfl | rfl
    · exact hd.trans hs.level_grid
    · rw [(segment_tip_axes s).2]
      exact hd.trans hs.level_grid
  by_cases h : s.dir = 0
  · simpa only [along,across,h,ite_true] using And.intro ha hb
  · simpa only [along,across,h,ite_false] using And.intro hb ha

private theorem comparable_different_side {N : ℕ} {c d : MeshCell} {s t : MeshSegment}
    (hc : LayerCell N c) (hd : LayerCell N d)
    (hs : SegmentData N c s) (ht : SegmentData N d t)
    (hside : c.side < d.side) (hne : s ≠ t)
    {y : Site 0 0} (hy : y ∈ s.sites) (hy' : y ∈ t.sites) :
    (y = s.start ∨ y = s.tip) ∧ (y = t.start ∨ y = t.tip) := by
  have hcy := (mem_boundary hc.pos).mp (hs.sub_boundary hc hy)
  have hdy := (mem_boundary hd.pos).mp (ht.sub_boundary hd hy')
  obtain ⟨hside',hdepth⟩ := hc.meet_double hd hcy.1 hdy.1 hside
  have hsfull : s.len = c.side := by
    have hle := hs.short
    by_contra hne
    have := hs.split_depth hy (by omega)
    omega
  have htpos := ht.pos
  have htle := ht.short
  have htlong := ht.long
  by_cases htfull : t.len = d.side
  · have hty := ht.full_depth_endpoint hd hy' htfull (by have := hc.pos; omega) hdepth
    have hg := endpoint_grid_both ht hty
    have hdiv : (s.len : ℤ) ∣ (t.len : ℤ) := by
      rw [hsfull,htfull,hside']
      exact_mod_cast (dvd_mul_left c.side 2)
    have hgrid : (s.len : ℤ) ∣ along s.dir y := by
      unfold along
      split <;> exact hdiv.trans (by tauto)
    exact ⟨hs.endpoint_of_grid hy hgrid,hty⟩
  · have hlen : s.len = t.len := by
      obtain ⟨j,hj⟩ := ht.divides
      have hj₂ : 2 ≤ j := by
        by_contra! hn
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> simp_all
      have h2 : 2*t.len ≤ d.side := by
        rw [hj,Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ hj₂
      omega
    by_cases hdir : s.dir = t.dir
    · exact ⟨same_length_endpoint hs ht hdir hlen hne hy hy',
        same_length_endpoint ht hs hdir.symm hlen.symm (Ne.symm hne) hy' hy⟩
    · exact ⟨perpendicular_endpoint hs ht hdir (hlen ▸ ht.divides) hy hy',
        perpendicular_endpoint ht hs (Ne.symm hdir) (hlen.symm ▸ hs.divides) hy' hy⟩

theorem segments_meet {N : ℕ} {c d : MeshCell} {s t : MeshSegment}
    (hc : LayerCell N c) (hd : LayerCell N d)
    (hs : SegmentData N c s) (ht : SegmentData N d t) (hne : s ≠ t)
    {y : Site 0 0} (hy : y ∈ s.sites) (hy' : y ∈ t.sites) :
    (y = s.start ∨ y = s.tip) ∧ (y = t.start ∨ y = t.tip) := by
  rcases lt_trichotomy c.side d.side with h | h | h
  · exact comparable_different_side hc hd hs ht h hne hy hy'
  · exact comparable_same_side hs ht h hne hy hy'
  · exact (comparable_different_side hd hc ht hs h (Ne.symm hne) hy' hy).symm

theorem segment_outer_endpoint {N : ℕ} {c : MeshCell} {s : MeshSegment}
    (hc : LayerCell N c) (hs : SegmentData N c s)
    {y : Site 0 0} (hy : y ∈ s.sites) (hb : y ∈ (⟨0,N⟩ : MeshCell).boundary) :
    y = s.start ∨ y = s.tip := by
  have hN : 0 < N := hc.pos.trans_le hc.side_le
  have hcy := (mem_boundary hc.pos).mp (hs.sub_boundary hc hy)
  have hdep := hc.depth_bounds hcy.1
  have hh := hc.layer
  rw [mem_boundary hN,mem_cell] at hb
  change (0 ≤ X y ∧ X y ≤ 0+(N : ℤ) ∧ 0 ≤ Y y ∧ Y y ≤ 0+(N : ℤ)) ∧
    (X y = 0 ∨ X y = 0+(N : ℤ) ∨ Y y = 0 ∨ Y y = 0+(N : ℤ)) at hb
  have hdepth : depth N y = 0 := by unfold depth; omega
  have hlen : s.len = 1 := by have := hs.pos; have := hs.short; omega
  apply hs.endpoint_of_grid hy
  rw [hlen]
  simp

end SigmaModel.Replace.MeshProof

