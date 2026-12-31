module

public import SigmaModel.Proofs.Exp.WeightSplit.LocalData
public import SigmaModel.Proofs.Exp.WeightSplit.Mask

/-!
# Buffered read sets for WeightSplit (L1471, L1501–L1505)

The retained arguments fit into inner neighbourhoods with room for
the covariance window. Two disjoint supports cannot share a retained mark test.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- Inner neighbourhoods of the placements of a selection. -/
noncomputable def readBlocks (C : Finset (StepLabel G G')) : Finset G' :=
  C.biUnion fun l => wide X.g X.T' X.M (if l.IsMark then 30 else 15) (X.place l)

private theorem wide_dist (hg : X.g.IsLawful) {P : Finset G'} {t : ℝ} {Y : G'}
    (hy : Y ∈ wide X.g X.T' X.M t P) :
    ∃ Z ∈ P, (X.g.side : ℝ) * X.T'.dist Z Y ≤ t * X.M + 3 * X.g.side := by
  obtain ⟨Z,hZ,h⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
  refine ⟨Z,hZ,?_⟩
  have hd := ObsTorus.dist_le X.T' (x := Z) (y := X.T'.proj w) (z := w - X.T'.lift Z)
    (by simp [X.T'.proj_lift])
  have hnorm := (Finset.mem_filter.mp hw).2
  have hs : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have ht := (le_div_iff₀ hs).mp
    (show euclNorm (w - X.T'.lift Z) ≤ (t * X.M + 3 * X.g.side) / X.g.side by
      rw [add_div, mul_div_cancel_right₀ _ hs.ne']
      exact hnorm)
  nlinarith [mul_le_mul_of_nonneg_left hd hs.le]

theorem read_buffer (hg : X.g.IsLawful) (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (C : Finset (StepLabel G G')) :
    wide X.g X.T' X.M 1 (readBlocks X C) ⊆ supportUnion X.supp C := by
  intro Y hy
  obtain ⟨Z,hZ,hd⟩ := wide_dist X hg hy
  obtain ⟨l,hl,hZ⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨o,ho,hd'⟩ := wide_dist X hg hZ
  have htriangle := mul_le_mul_of_nonneg_left (ObsEnergy.dist_triangle X.T' o Z Y)
    (Nat.cast_nonneg (α := ℝ) X.g.side)
  rw [mul_add] at htriangle
  refine Finset.mem_biUnion.mpr ⟨l,hl,?_⟩
  unfold StepOn.supp
  apply wide_of_dist X hg ho
  by_cases hm : l.IsMark
  · simp only [ite_eq_left hm] at hd' ⊢
    linarith
  · simp only [ite_eq_right hm] at hd' ⊢
    linarith

theorem read_subset (hg : X.g.IsLawful) (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (C : Finset (StepLabel G G')) : readBlocks X C ⊆ supportUnion X.supp C := by
  intro Y hy
  apply read_buffer X hg hM C
  apply wide_of_dist X hg hy
  have hd : X.T'.dist Y Y ≤ 0 := by
    simpa [euclNorm] using ObsTorus.dist_le X.T' (x := Y) (y := Y) (z := 0) (by simp)
  have hz := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) X.g.side)
  linarith [Nat.cast_nonneg (α := ℝ) X.M]

/-- Positions with room for the retained stencils inside the read set. -/
@[expose] def Core (C : Finset (StepLabel G G')) (a : Lattice) : Prop :=
  ∃ l ∈ C, ∃ o ∈ X.place l,
    Close X.T (X.g.blockPlace (X.T'.lift o)) a ((if l.IsMark then 25 else 12) * X.M)

theorem core_place {C : Finset (StepLabel G G')} {l : StepLabel G G'} (hl : l ∈ C)
    {o : G'} (ho : o ∈ X.place l) :
    Core X C (X.g.blockPlace (X.T'.lift o)) := by
  refine ⟨l,hl,o,ho,0,map_zero _,?_⟩
  simp [euclNorm]
  split <;> positivity

theorem core_mark (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C : Finset (StepLabel G G')}
    {a : Lattice} (ha : X.Near (StepOn.patternOf C) 20 a) : Core X C a := by
  obtain ⟨k,hk,hd⟩ := ha
  obtain ⟨l,hl,hm,o,ho,hc'⟩ := mark_centre X hg hc hk
  refine ⟨l,hl,o,ho,?_⟩
  rw [ite_eq_left hm]
  exact (hc'.symm.trans (Close.of_le hd).symm).mono (by
    have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
    linarith)

theorem block_read (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {C : Finset (StepLabel G G')} {a : Lattice} (ha : Core X C a)
    {Y : G'} (hY : Close X.T a (X.g.blockPlace (X.T'.lift Y)) X.M) :
    Y ∈ readBlocks X C := by
  obtain ⟨l,hl,o,ho,h⟩ := ha
  refine Finset.mem_biUnion.mpr ⟨l,hl, mem_wide hg hc ho ((h.trans hY).mono ?_)⟩
  split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) X.M]

theorem site_read (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C : Finset (StepLabel G G')}
    {a : Lattice} (ha : Core X C a) {x : G}
    (hx : Close X.T a (X.T.sitePlace x) (X.M / 2 : ℝ)) :
    x ∈ X.sites (readBlocks X C) := by
  apply (sites_mem X hg hc _ _).mpr
  exact block_read X hg hc ha ((hx.trans (site_parent hg hc x)).mono (by linarith))

theorem near_union {C D : Finset (StepLabel G G')} (t : ℝ) (a : Lattice) :
    X.Near (StepOn.patternOf (C ∪ D)) t a ↔
      X.Near (StepOn.patternOf C) t a ∨ X.Near (StepOn.patternOf D) t a := by
  constructor
  · rintro ⟨m,hm,hd⟩
    obtain ⟨l, hl, hml⟩ := Finset.mem_biUnion.mp hm
    rcases Finset.mem_union.mp hl with hl | hl
    · exact Or.inl ⟨m,Finset.mem_biUnion.mpr ⟨l,hl,hml⟩,hd⟩
    · exact Or.inr ⟨m,Finset.mem_biUnion.mpr ⟨l,hl,hml⟩,hd⟩
  · rintro (⟨m,hm,hd⟩ | ⟨m,hm,hd⟩)
    · obtain ⟨l,hl,hml⟩ := Finset.mem_biUnion.mp hm
      exact ⟨m,Finset.mem_biUnion.mpr ⟨l,Finset.mem_union_left _ hl,hml⟩,hd⟩
    · obtain ⟨l,hl,hml⟩ := Finset.mem_biUnion.mp hm
      exact ⟨m,Finset.mem_biUnion.mpr ⟨l,Finset.mem_union_right _ hl,hml⟩,hd⟩

theorem near_disjoint (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {t u : ℝ} (ht : t ≤ 20) (hu : u ≤ 20) {a : Lattice}
    (hC : X.Near (StepOn.patternOf C) t a) (hD : X.Near (StepOn.patternOf D) u a) :
    False := by
  obtain ⟨k,hk,hd⟩ := hC
  obtain ⟨l,hl,hm,o,ho,hc'⟩ := mark_centre X hg hc hk
  obtain ⟨k',hk',hd'⟩ := hD
  obtain ⟨l',hl',hm',o',ho',hc''⟩ := mark_centre X hg hc hk'
  have hclose := ((hc'.symm.trans (Close.of_le hd).symm).trans (Close.of_le hd')).trans hc''
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have htM := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) X.M)
  have huM := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) X.M)
  have hmem : o' ∈ X.supp l := by
    rw [StepOn.supp, ite_eq_left hm]
    exact mem_wide hg hc ho (hclose.mono (by linarith))
  exact Finset.disjoint_left.mp hdisj (Finset.mem_biUnion.mpr ⟨l,hl,hmem⟩)
    (Finset.mem_biUnion.mpr ⟨l',hl',place_subset_support X hg hc l' ho'⟩)

end SigmaModel.ExpWeightSplit
