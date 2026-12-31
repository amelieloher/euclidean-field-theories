module

public import SigmaModel.Proofs.Replace.Mesh.CellLayers

/-! Dyadic faces and hanging midpoints for P2:L1385–1387. -/

public section

namespace SigmaModel.Replace.MeshProof

open Finset

@[expose] def along (i : Fin 2) (x : Site 0 0) : ℤ := if i = 0 then X x else Y x
@[expose] def across (i : Fin 2) (x : Site 0 0) : ℤ := if i = 0 then Y x else X x

def fromCoords (i : Fin 2) (a b : ℤ) : Site 0 0 :=
  if i = 0 then (a,b) else (b,a)

@[simp] theorem along_fromCoords (i : Fin 2) (a b : ℤ) :
    along i (fromCoords i a b) = a := by
  by_cases hi : i = 0 <;> simp [along,fromCoords,hi,X,Y]

@[simp] theorem across_fromCoords (i : Fin 2) (a b : ℤ) :
    across i (fromCoords i a b) = b := by
  by_cases hi : i = 0 <;> simp [across,fromCoords,hi,X,Y]

theorem coords_inj {i : Fin 2} {x y : Site 0 0}
    (ha : along i x = along i y) (hb : across i x = across i y) : x = y := by
  by_cases hi : i = 0
  · simp only [along,across,hi,ite_true] at ha hb
    exact Prod.ext ha hb
  · simp only [along,across,hi,ite_false] at ha hb
    exact Prod.ext hb ha

theorem mem_cell_axes (i : Fin 2) {c : MeshCell} {x : Site 0 0} :
    x ∈ c.sites ↔ along i c.origin ≤ along i x ∧
      along i x ≤ along i c.origin+(c.side : ℤ) ∧
      across i c.origin ≤ across i x ∧ across i x ≤ across i c.origin+(c.side : ℤ) := by
  rw [mem_cell]
  by_cases hi : i = 0 <;> simp only [along,across,hi,ite_true,ite_false]; tauto

theorem mem_boundary_axes (i : Fin 2) {c : MeshCell} {x : Site 0 0} (hc : 0 < c.side) :
    x ∈ c.boundary ↔ x ∈ c.sites ∧
      (along i x = along i c.origin ∨ along i x = along i c.origin+(c.side : ℤ) ∨
       across i x = across i c.origin ∨ across i x = across i c.origin+(c.side : ℤ)) := by
  rw [mem_boundary hc]
  by_cases hi : i = 0 <;> simp only [along,across,hi,ite_true,ite_false]; tauto

theorem depth_axes (N : ℕ) (i : Fin 2) (x : Site 0 0) :
    depth N x = min (min (along i x) (across i x))
      (min ((N : ℤ)-along i x) ((N : ℤ)-across i x)) := by
  unfold depth along across
  split_ifs <;> omega

theorem layer_axes_grid {N : ℕ} {c : MeshCell} (hc : LayerCell N c) (i : Fin 2) :
    (c.side : ℤ) ∣ along i c.origin ∧ (c.side : ℤ) ∣ across i c.origin := by
  unfold along across
  split_ifs
  · exact ⟨hc.gridX,hc.gridY⟩
  · exact ⟨hc.gridY,hc.gridX⟩

theorem walk_coords (i : Fin 2) (x : Site 0 0) (n : ℕ) :
    along i (x+n • step 0 0 i) = along i x+(n : ℤ) ∧
      across i (x+n • step 0 0 i) = across i x := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change X (x+n • step 0 0 0) = X x+(n : ℤ) ∧
      Y (x+n • step 0 0 0) = Y x
    simp only [step, Matrix.cons_val_zero]
    change X (x+n • (1,0)) = X x+(n : ℤ) ∧ Y (x+n • (1,0)) = Y x
    have h : (n • ((1,0) : Site 0 0)) = ((n : ℤ),0) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [succ_nsmul,ih]
        apply Prod.ext
        · change (n : ℤ)+1 = ((n+1 : ℕ) : ℤ)
          omega
        · rfl
    rw [h]
    exact ⟨rfl,by change Y x+0 = Y x; omega⟩
  · change Y (x+n • step 0 0 1) = Y x+(n : ℤ) ∧
      X (x+n • step 0 0 1) = X x
    have h : (n • ((0,1) : Site 0 0)) = (0,(n : ℤ)) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [succ_nsmul,ih]
        apply Prod.ext
        · rfl
        · change (n : ℤ)+1 = ((n+1 : ℕ) : ℤ)
          omega
    have hs : step 0 0 (1 : Fin 2) = (0,1) := by simp [step]
    rw [hs,h]
    exact ⟨rfl,by change X x+0 = X x; omega⟩

theorem segment_tip_axes (s : MeshSegment) :
    along s.dir s.tip = along s.dir s.start+(s.len : ℤ) ∧
      across s.dir s.tip = across s.dir s.start := walk_coords _ _ _

theorem mem_segment_sites {s : MeshSegment} {x : Site 0 0} :
    x ∈ s.sites ↔ along s.dir s.start ≤ along s.dir x ∧
      along s.dir x ≤ along s.dir s.start+(s.len : ℤ) ∧
      across s.dir x = across s.dir s.start := by
  constructor
  · intro hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    have hw := walk_coords s.dir s.start n
    have := mem_range.mp hn
    omega
  · intro h
    let n := (along s.dir x-along s.dir s.start).toNat
    have hn : (n : ℤ) = along s.dir x-along s.dir s.start := Int.toNat_of_nonneg (by omega)
    refine mem_image.mpr ⟨n,mem_range.mpr (by omega),?_⟩
    have hw := walk_coords s.dir s.start n
    exact coords_inj (i := s.dir) (by omega) (by omega)

theorem mem_segment_bonds {s : MeshSegment} {e : Bond 0} :
    e ∈ s.bonds ↔ e.2 = s.dir ∧ along s.dir s.start ≤ along s.dir e.1 ∧
      along s.dir e.1 < along s.dir s.start+(s.len : ℤ) ∧
      across s.dir e.1 = across s.dir s.start := by
  constructor
  · intro he
    obtain ⟨n,hn,rfl⟩ := mem_image.mp he
    have hw := walk_coords s.dir s.start n
    have := mem_range.mp hn
    refine ⟨rfl,?_,?_,hw.2⟩
    · change along s.dir s.start ≤ along s.dir (s.start+n • step 0 0 s.dir)
      omega
    · change along s.dir (s.start+n • step 0 0 s.dir) < along s.dir s.start+(s.len : ℤ)
      omega
  · intro h
    let n := (along s.dir e.1-along s.dir s.start).toNat
    have hn : (n : ℤ) = along s.dir e.1-along s.dir s.start := Int.toNat_of_nonneg (by omega)
    refine mem_image.mpr ⟨n,mem_range.mpr (by omega),?_⟩
    have hw := walk_coords s.dir s.start n
    have h₁ : along s.dir (s.start+n • step 0 0 s.dir) = along s.dir e.1 := by omega
    have h₂ : across s.dir (s.start+n • step 0 0 s.dir) = across s.dir e.1 := by omega
    exact Prod.ext (coords_inj h₁ h₂) h.1.symm

@[expose] def faceLevel (c : MeshCell) (i : Fin 2) (b : Bool) : ℤ :=
  across i c.origin + if b then (c.side : ℤ) else 0

def splitFace (N : ℕ) (c : MeshCell) (i : Fin 2) (b : Bool) : Prop :=
  1 < c.side ∧ (faceLevel c i b = c.side ∨ faceLevel c i b = (N : ℤ)-c.side)

def facePart (c : MeshCell) (i : Fin 2) (b : Bool) (off len : ℕ) : MeshSegment :=
  ⟨fromCoords i (along i c.origin+off) (faceLevel c i b),i,len⟩

noncomputable def faceSegments (N : ℕ) (c : MeshCell) (i : Fin 2) (b : Bool) :
    Finset MeshSegment := by
  classical
  exact if splitFace N c i b then
    {facePart c i b 0 (c.side/2),facePart c i b (c.side/2) (c.side/2)}
  else {facePart c i b 0 c.side}

noncomputable def cellSegments (N : ℕ) (c : MeshCell) : Finset MeshSegment :=
  (faceSegments N c 0 false ∪ faceSegments N c 0 true) ∪
    (faceSegments N c 1 false ∪ faceSegments N c 1 true)

theorem mem_cellSegments {N : ℕ} {c : MeshCell} {s : MeshSegment} :
    s ∈ cellSegments N c ↔ ∃ b : Bool, s ∈ faceSegments N c s.dir b := by
  classical
  unfold cellSegments
  simp only [mem_union]
  have hdir (i : Fin 2) (b : Bool) (h : s ∈ faceSegments N c i b) : s.dir = i := by
    unfold faceSegments at h
    split at h <;> simp only [mem_insert,mem_singleton] at h
    · rcases h with rfl | rfl <;> rfl
    · rw [h]
      rfl
  constructor
  · rintro ((h | h) | (h | h))
    · exact ⟨false,by rwa [hdir _ _ h]⟩
    · exact ⟨true,by rwa [hdir _ _ h]⟩
    · exact ⟨false,by rwa [hdir _ _ h]⟩
    · exact ⟨true,by rwa [hdir _ _ h]⟩
  · rintro ⟨b,h⟩
    have hi : s.dir = 0 ∨ s.dir = 1 := by omega
    rcases hi with hi | hi <;> cases b <;> simp_all

theorem cellSegments_card (N : ℕ) (c : MeshCell) : (cellSegments N c).card ≤ 8 := by
  classical
  have h (i : Fin 2) (b : Bool) : (faceSegments N c i b).card ≤ 2 := by
    unfold faceSegments
    split
    · exact (card_insert_le _ _).trans (by simp)
    · simp
  have h₀ := h 0 false
  have h₁ := h 0 true
  have h₂ := h 1 false
  have h₃ := h 1 true
  unfold cellSegments
  have ha := card_union_le (faceSegments N c 0 false) (faceSegments N c 0 true)
  have hb := card_union_le (faceSegments N c 1 false) (faceSegments N c 1 true)
  have hab := card_union_le (faceSegments N c 0 false ∪ faceSegments N c 0 true)
    (faceSegments N c 1 false ∪ faceSegments N c 1 true)
  omega

theorem side_even {N : ℕ} {c : MeshCell} (hc : LayerCell N c) (hh : 1 < c.side) :
    c.side = 2*(c.side/2) := by
  obtain ⟨j,hj⟩ := hc.power
  cases j with
  | zero => simp at hj; omega
  | succ j =>
    rw [hj,pow_succ]
    omega

theorem face_decomp {N : ℕ} {c : MeshCell} {i : Fin 2} {b : Bool}
    {s : MeshSegment} (hs : s ∈ faceSegments N c i b) :
    (¬ splitFace N c i b ∧ s = facePart c i b 0 c.side) ∨
    (splitFace N c i b ∧
      (s = facePart c i b 0 (c.side/2) ∨ s = facePart c i b (c.side/2) (c.side/2))) := by
  unfold faceSegments at hs
  split at hs
  · exact Or.inr ⟨by assumption,by simpa only [mem_insert,mem_singleton] using hs⟩
  · exact Or.inl ⟨by assumption,mem_singleton.mp hs⟩

structure SegmentData (N : ℕ) (c : MeshCell) (s : MeshSegment) : Prop where
  pos : 0 < s.len
  short : s.len ≤ c.side
  long : c.side ≤ 2*s.len
  start_ge : along s.dir c.origin ≤ along s.dir s.start
  end_le : along s.dir s.start+(s.len : ℤ) ≤ along s.dir c.origin+(c.side : ℤ)
  level : across s.dir s.start = across s.dir c.origin ∨
    across s.dir s.start = across s.dir c.origin+(c.side : ℤ)
  base_grid : (s.len : ℤ) ∣ along s.dir s.start
  level_grid : (c.side : ℤ) ∣ across s.dir s.start
  split_rule : s.len < c.side ↔ 1 < c.side ∧
    (across s.dir s.start = c.side ∨ across s.dir s.start = (N : ℤ)-c.side)
  divides : s.len ∣ c.side

private theorem face_data_aux {N : ℕ} {c : MeshCell} (hc : LayerCell N c)
    (i : Fin 2) (b : Bool) (off len : ℕ)
    (hpos : 0 < len) (hshort : len ≤ c.side) (hlong : c.side ≤ 2*len)
    (hoff : off+len ≤ c.side) (hoffdiv : len ∣ off) (hdiv : len ∣ c.side)
    (hsplit : len < c.side ↔ splitFace N c i b) :
    SegmentData N c (facePart c i b off len) := by
  have hg := layer_axes_grid hc i
  have hdiv' : (len : ℤ) ∣ (c.side : ℤ) := by exact_mod_cast hdiv
  have hoff' : (len : ℤ) ∣ (off : ℤ) := by exact_mod_cast hoffdiv
  have hl : faceLevel c i b = across i c.origin ∨
      faceLevel c i b = across i c.origin+(c.side : ℤ) := by
    cases b <;> simp [faceLevel]
  constructor
  · exact hpos
  · exact hshort
  · exact hlong
  · change along i c.origin ≤ along i (fromCoords i (along i c.origin+off) (faceLevel c i b))
    rw [along_fromCoords]
    omega
  · change along i (fromCoords i (along i c.origin+off) (faceLevel c i b))+(len : ℤ) ≤
      along i c.origin+(c.side : ℤ)
    rw [along_fromCoords]
    omega
  · change across i (fromCoords i (along i c.origin+off) (faceLevel c i b)) = across i c.origin ∨
      across i (fromCoords i (along i c.origin+off) (faceLevel c i b)) =
        across i c.origin+(c.side : ℤ)
    simpa only [across_fromCoords] using hl
  · change (len : ℤ) ∣ along i (fromCoords i (along i c.origin+off) (faceLevel c i b))
    rw [along_fromCoords]
    exact dvd_add (hdiv'.trans hg.1) hoff'
  · change (c.side : ℤ) ∣ across i (fromCoords i (along i c.origin+off) (faceLevel c i b))
    rw [across_fromCoords]
    rcases hl with h | h
    · rw [h]
      exact hg.2
    · rw [h]
      exact dvd_add hg.2 (dvd_refl _)
  · simpa only [facePart,across_fromCoords,splitFace] using hsplit
  · exact hdiv

theorem segment_data {N : ℕ} {c : MeshCell} (hc : LayerCell N c)
    {s : MeshSegment} (hs : s ∈ cellSegments N c) : SegmentData N c s := by
  obtain ⟨b,hb⟩ := mem_cellSegments.mp hs
  generalize hi : s.dir = i at hb
  rcases face_decomp hb with ⟨hn,rfl⟩ | ⟨hh,hs⟩
  · exact face_data_aux hc i b 0 c.side hc.pos (by omega) (by omega)
      (by omega) (dvd_zero _) (dvd_refl _) (by simp [hn])
  · have hgt := hh.1
    have he := side_even hc hgt
    have hpos : 0 < c.side/2 := by omega
    have hdiv : c.side/2 ∣ c.side := ⟨2,by omega⟩
    rcases hs with rfl | rfl
    · exact face_data_aux hc i b 0 (c.side/2) hpos (by omega) (by omega)
        (by omega) (dvd_zero _) hdiv (by simp [hh]; omega)
    · exact face_data_aux hc i b (c.side/2) (c.side/2) hpos (by omega) (by omega)
        (by omega) (dvd_refl _) hdiv (by simp [hh]; omega)

theorem SegmentData.sub_boundary {N : ℕ} {c : MeshCell} {s : MeshSegment}
    (hc : LayerCell N c) (hs : SegmentData N c s) :
    s.sites ⊆ c.boundary := by
  intro x hx
  rw [mem_segment_sites] at hx
  rw [mem_boundary_axes s.dir hc.pos,mem_cell_axes s.dir]
  have ha := hs.start_ge
  have hb := hs.end_le
  have hl := hs.level
  omega

theorem face_cover_site {N : ℕ} {c : MeshCell} (hc : LayerCell N c)
    {i : Fin 2} {b : Bool} {x : Site 0 0}
    (hlo : along i c.origin ≤ along i x)
    (hhi : along i x ≤ along i c.origin+(c.side : ℤ))
    (hlevel : across i x = faceLevel c i b) :
    ∃ s ∈ faceSegments N c i b, x ∈ s.sites := by
  classical
  by_cases hs : splitFace N c i b
  · have he := side_even hc hs.1
    by_cases hx : along i x ≤ along i c.origin+(c.side/2 : ℕ)
    · refine ⟨facePart c i b 0 (c.side/2),by simp [faceSegments,hs],?_⟩
      rw [mem_segment_sites]
      simp only [facePart,along_fromCoords,across_fromCoords,Nat.cast_zero,add_zero]
      exact ⟨hlo,hx,hlevel⟩
    · refine ⟨facePart c i b (c.side/2) (c.side/2),by simp [faceSegments,hs],?_⟩
      rw [mem_segment_sites]
      simp only [facePart,along_fromCoords,across_fromCoords]
      omega
  · refine ⟨facePart c i b 0 c.side,by simp [faceSegments,hs],?_⟩
    rw [mem_segment_sites]
    simp only [facePart,along_fromCoords,across_fromCoords,Nat.cast_zero,add_zero]
    exact ⟨hlo,hhi,hlevel⟩

theorem face_cover_bond {N : ℕ} {c : MeshCell} (hc : LayerCell N c)
    {e : Bond 0} {b : Bool}
    (hlo : along e.2 c.origin ≤ along e.2 e.1)
    (hhi : along e.2 e.1 < along e.2 c.origin+(c.side : ℤ))
    (hlevel : across e.2 e.1 = faceLevel c e.2 b) :
    ∃ s ∈ faceSegments N c e.2 b, e ∈ s.bonds := by
  classical
  by_cases hs : splitFace N c e.2 b
  · have he := side_even hc hs.1
    by_cases hx : along e.2 e.1 < along e.2 c.origin+(c.side/2 : ℕ)
    · refine ⟨facePart c e.2 b 0 (c.side/2),by simp [faceSegments,hs],?_⟩
      rw [mem_segment_bonds]
      simp only [facePart,along_fromCoords,across_fromCoords,Nat.cast_zero,add_zero]
      exact ⟨trivial,hlo,hx,hlevel⟩
    · refine ⟨facePart c e.2 b (c.side/2) (c.side/2),by simp [faceSegments,hs],?_⟩
      rw [mem_segment_bonds]
      simp only [facePart,along_fromCoords,across_fromCoords]
      exact ⟨trivial,by omega,by omega,hlevel⟩
  · refine ⟨facePart c e.2 b 0 c.side,by simp [faceSegments,hs],?_⟩
    rw [mem_segment_bonds]
    simp only [facePart,along_fromCoords,across_fromCoords,Nat.cast_zero,add_zero]
    exact ⟨trivial,hlo,hhi,hlevel⟩

theorem face_mem_cellSegments {N : ℕ} {c : MeshCell} {i : Fin 2} {b : Bool}
    {s : MeshSegment} (hs : s ∈ faceSegments N c i b) : s ∈ cellSegments N c := by
  apply mem_cellSegments.mpr
  have hi : s.dir = i := by
    rcases face_decomp hs with ⟨_,rfl⟩ | ⟨_,rfl | rfl⟩ <;> rfl
  exact ⟨b,by rwa [hi]⟩

end SigmaModel.Replace.MeshProof


