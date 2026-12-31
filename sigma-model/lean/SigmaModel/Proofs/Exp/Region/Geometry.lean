module

public import SigmaModel.Proofs.Exp.Marginals.Proof

/-!
# Read sets for RegionFree (L1471, L1501–L1505)

The sites actually inspected by the retained factors lie inside the support,
with room for the one-M window buffer.
-/

public section

namespace SigmaModel.ExpRegion

open ExpMarginals Bg.Polymer
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- The blocks needed by the factors, excluding the outer covariance buffer. -/
noncomputable def readBlocks (C : Finset (StepLabel G G')) : Finset G' := by
  classical
  exact C.biUnion fun l => wide X.g X.T' X.M (if l.IsMark then 30 else 15) (X.place l)

/-- Membership in a buffered block set implies a bound in the quotient distance. -/
theorem wide_dist {P : Finset G'} {t : ℝ} {Y : G'} (hy : Y ∈ wide X.g X.T' X.M t P)
    (hg : X.g.IsLawful) :
    ∃ Z ∈ P, (X.g.side : ℝ) * X.T'.dist Z Y ≤ t * X.M + 3 * X.g.side := by
  classical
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

/-- A quotient distance bound implies membership in the buffered block set. -/
theorem mem_wide_dist (hg : X.g.IsLawful) {P : Finset G'} {t : ℝ} {Y Z : G'}
    (hZ : Z ∈ P) (h : (X.g.side : ℝ) * X.T'.dist Z Y ≤ t * X.M) :
    Y ∈ wide X.g X.T' X.M t P := by
  classical
  have hs : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  obtain ⟨w,hw,hn⟩ := ObsTorus.exists_shortest X.T' Z Y
  have he : euclNorm (X.T'.lift Z + w - X.T'.lift Z) ≤ t * X.M / X.g.side + 3 := by
    rw [add_sub_cancel_left,hn]
    have h' : X.T'.dist Z Y ≤ t * X.M / X.g.side :=
      (le_div_iff₀ hs).mpr (by rwa [mul_comm])
    linarith
  refine Finset.mem_biUnion.mpr ⟨Z,hZ,Finset.mem_image.mpr
    ⟨X.T'.lift Z + w, ?_, by rw [map_add,X.T'.proj_lift,hw]; abel⟩⟩
  refine Finset.mem_filter.mpr ⟨?_,he⟩
  rw [Finset.mem_Icc]
  constructor <;> intro k
  all_goals
    have hcoord := (ObsTorus.coord_abs_le (X.T'.lift Z + w - X.T'.lift Z) k).trans
      (he.trans (Nat.le_ceil _))
    rw [abs_le] at hcoord
    simp only [Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add] at hcoord
    first
    | exact_mod_cast (show (X.T'.lift Z k : ℝ) - ⌈t * X.M / X.g.side + 3⌉₊ ≤
        (X.T'.lift Z k : ℝ) + w k by linarith [hcoord.1])
    | exact_mod_cast (show (X.T'.lift Z k : ℝ) + w k ≤
        (X.T'.lift Z k : ℝ) + ⌈t * X.M / X.g.side + 3⌉₊ by linarith [hcoord.2])

/-- The read sets have a full one-M buffer inside the union of the supports. -/
theorem read_buffer (hg : X.g.IsLawful) (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (C : Finset (StepLabel G G')) :
    wide X.g X.T' X.M 1 (readBlocks X C) ⊆ supportUnion X.supp C := by
  classical
  intro Y hy
  obtain ⟨Z,hZ,hd⟩ := wide_dist X hy hg
  obtain ⟨l,hl,hZ⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨o,ho,hd'⟩ := wide_dist X hZ hg
  have htriangle := mul_le_mul_of_nonneg_left (ObsEnergy.dist_triangle X.T' o Z Y)
    (Nat.cast_nonneg (α := ℝ) X.g.side)
  rw [mul_add] at htriangle
  refine Finset.mem_biUnion.mpr ⟨l,hl,?_⟩
  unfold StepOn.supp
  apply mem_wide_dist X hg ho
  by_cases hm : l.IsMark
  · simp only [ite_eq_left hm] at hd' ⊢
    linarith
  · simp only [ite_eq_right hm] at hd' ⊢
    linarith

open Classical in
/-- A location near a label's placement belongs to its read set. -/
theorem mem_read (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {C : Finset (StepLabel G G')} {l : StepLabel G G'} (hl : l ∈ C)
    {o Y : G'} (ho : o ∈ X.place l)
    (h : Close X.T (X.g.blockPlace (X.T'.lift o)) (X.g.blockPlace (X.T'.lift Y))
      ((if l.IsMark then 30 else 15) * X.M)) :
    Y ∈ readBlocks X C := by
  classical
  exact Finset.mem_biUnion.mpr ⟨l,hl,mem_wide hg hc ho h⟩

/-- A place is well inside a label's support, leaving a full M for the stencils. -/
def Core (C : Finset (StepLabel G G')) (a : Lattice) : Prop := by
  classical
  exact ∃ l ∈ C, ∃ o ∈ X.place l,
    Close X.T (X.g.blockPlace (X.T'.lift o)) a ((if l.IsMark then 25 else 12) * X.M)

theorem core_of_place {C : Finset (StepLabel G G')} {l : StepLabel G G'} (hl : l ∈ C)
    {o : G'} (ho : o ∈ X.place l) :
    Core X C (X.g.blockPlace (X.T'.lift o)) := by
  classical
  refine ⟨l,hl,o,ho,0,map_zero _,?_⟩
  simp [euclNorm]
  split <;> positivity

theorem core_of_mark (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C : Finset (StepLabel G G')}
    {a : Lattice} (ha : X.Near (StepOn.patternOf C) 20 a) : Core X C a := by
  classical
  obtain ⟨k,hk,hd⟩ := ha
  obtain ⟨l,hl,hm,o,ho,hc'⟩ := mark_centre X hg hc hk
  refine ⟨l,hl,o,ho,?_⟩
  rw [ite_eq_left hm]
  have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  exact (hc'.symm.trans (Close.of_le hd).symm).mono (by linarith)

theorem core_block (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {C : Finset (StepLabel G G')} {a : Lattice} (ha : Core X C a)
    {Y : G'} (hy : Close X.T a (X.g.blockPlace (X.T'.lift Y)) X.M) :
    Y ∈ readBlocks X C := by
  classical
  obtain ⟨l,hl,o,ho,h⟩ := ha
  apply mem_read X hg hc hl ho
  apply (h.trans hy).mono
  split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) X.M]

theorem core_site (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C : Finset (StepLabel G G')}
    {a : Lattice} (ha : Core X C a) {x : G}
    (hx : Close X.T a (X.T.sitePlace x) (X.M / 2 : ℝ)) :
    x ∈ X.sites (readBlocks X C) := by
  apply (sites_mem X hg hc _ _).mpr
  exact core_block X hg hc ha ((hx.trans (site_parent hg hc x)).mono (by linarith))

theorem read_subset_support (hg : X.g.IsLawful)
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (C : Finset (StepLabel G G')) :
    readBlocks X C ⊆ supportUnion X.supp C := by
  intro Y hy
  apply read_buffer X hg hM C
  apply mem_wide_dist X hg hy
  have hd : X.T'.dist Y Y ≤ 0 := by
    simpa [euclNorm] using ObsTorus.dist_le X.T' (x := Y) (y := Y) (z := 0) (by simp)
  have hz := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) X.g.side)
  linarith [Nat.cast_nonneg (α := ℝ) X.M]

/-- The entire attachment cutoff belongs to the read set. -/
theorem att_read (hg : X.g.IsLawful) (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    {C : Finset (StepLabel G G')} {l : StepLabel G G'} (hl : l ∈ C) :
    wide X.g X.T' X.M 10 (X.place l) ⊆ readBlocks X C := by
  classical
  intro Y hy
  obtain ⟨Z,hZ,hd⟩ := wide_dist X hy hg
  refine Finset.mem_biUnion.mpr ⟨l,hl,mem_wide_dist X hg hZ ?_⟩
  split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) X.g.side]

end SigmaModel.ExpRegion

