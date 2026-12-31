module

public import SigmaModel.Proofs.Exp.Marginals.Geometry

/-!
# RegionMarginals: buffer containment
The support buffer at L1471 retains fixed and drawn sites (L1501–L1505).
-/

public section

namespace SigmaModel.ExpMarginals

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G')

theorem sites_mono {B S : Finset G'} (h : S ⊆ B) : X.sites S ⊆ X.sites B := by
  classical
  intro x hx
  obtain ⟨Y,hY,hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨Y,h hY,hx⟩

theorem edges_mono {B S : Finset G'} (h : S ⊆ B) : X.edges S ⊆ X.edges B := by
  classical
  intro e he
  have hm := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨sites_mono X h (Finset.mem_product.mp hm.1).1,Finset.mem_univ _⟩,
    sites_mono X h hm.2⟩

theorem coarse_edges_mono {B S : Finset G'} (h : S ⊆ B) :
    X.T'.bondsIn S ⊆ X.T'.bondsIn B := by
  classical
  intro e he
  have hm := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨h (Finset.mem_product.mp hm.1).1,Finset.mem_univ _⟩,h hm.2⟩

theorem free_mono {B S : Finset G'} (h : S ⊆ B) (m : Finset (Mark G G')) :
    X.free S m ⊆ X.free B m := by
  classical
  exact Finset.filter_subset_filter _ (sites_mono X h)

theorem rows_mono {B S : Finset G'} (h : S ⊆ B) (m : Finset (Mark G G')) :
    X.rows S m ⊆ X.rows B m := by
  classical
  apply Finset.filter_subset_filter
  exact Finset.disjSum_mono (Finset.product_subset_product (fun _ h => h)
    (edges_mono X h)) h

private theorem mark_support (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {C : Finset (StepLabel G G')} {Z : G'} (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    {a : Lattice} (hd : X.Near (StepOn.patternOf C) 14 a)
    (ha : Close X.T a (X.g.blockPlace (X.T'.lift Z)) X.g.side) :
    Z ∈ supportUnion X.supp C := by
  classical
  obtain ⟨m,hm,hn⟩ := hd
  obtain ⟨l,hl,hlm,Y,hY,hcY⟩ := mark_centre X hg hc hm
  have h : Close X.T (X.g.blockPlace (X.T'.lift Y))
      (X.g.blockPlace (X.T'.lift Z)) (50 * (X.M : ℝ)) :=
    ((hcY.symm.trans (Close.of_le hn).symm).trans ha).mono (by
      have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
      linarith)
  refine Finset.mem_biUnion.mpr ⟨l,hl,?_⟩
  unfold StepOn.supp
  rw [ite_eq_left hlm]
  exact mem_wide hg hc hY h

theorem fixed_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {C : Finset (StepLabel G G')} {B : Finset G'}
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hB : supportUnion X.supp C ⊆ B) :
    X.fixed B (StepOn.patternOf C) = X.fixed (supportUnion X.supp C) (StepOn.patternOf C) := by
  classical
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨_,hn⟩ := Finset.mem_filter.mp hx
    have hn' : X.Near (StepOn.patternOf C) 14 (X.T.sitePlace x) := by
      obtain ⟨m,hm,hd⟩ := hn
      exact ⟨m,hm,hd.trans (by linarith [Nat.cast_nonneg (α := ℝ) X.M])⟩
    exact Finset.mem_filter.mpr ⟨(sites_mem X hg hc _ _).mpr
      (mark_support X hg hc hM hn' (site_parent hg hc x)),hn⟩
  · exact Finset.filter_subset_filter _ (sites_mono X hB)

theorem drawn_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {C : Finset (StepLabel G G')} {B : Finset G'}
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hB : supportUnion X.supp C ⊆ B) :
    X.drawn B (StepOn.patternOf C) = X.drawn (supportUnion X.supp C) (StepOn.patternOf C) := by
  classical
  apply Finset.Subset.antisymm
  · intro Y hY
    obtain ⟨_,hn⟩ := Finset.mem_filter.mp hY
    have he : Close X.T (X.g.blockPlace (X.T'.lift Y))
        (X.g.blockPlace (X.T'.lift Y)) X.g.side :=
      ⟨0,map_zero _,by simp [euclNorm]⟩
    exact Finset.mem_filter.mpr ⟨mark_support X hg hc hM hn he,hn⟩
  · exact Finset.filter_subset_filter _ hB

theorem range_le : (X.range : ℝ) ≤ X.M / 100000 := by
  have h := Nat.div_mul_le_self X.M (10^5)
  have hh : (X.range : ℝ) * 100000 ≤ X.M := by
    exact_mod_cast h
  linarith

theorem cut_le : (cutRange X.M : ℝ) ≤ X.range := by
  exact_mod_cast Nat.div_le_self (X.M / 10^5) 10

/-- The one-M neighbourhood of a block covers all sites within half M of that block's sites. -/
theorem local_site (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {U S : Finset G'} {x z : G} (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (hU : wide X.g X.T' X.M 1 U ⊆ S) (hx : x ∈ X.sites U)
    (hz : Close X.T (X.T.sitePlace x) (X.T.sitePlace z) (X.M / 2 : ℝ)) :
    z ∈ X.sites S := by
  apply (sites_mem X hg hc _ _).mpr
  have hy := (sites_mem X hg hc _ _).mp hx
  have h := ((site_parent hg hc x).symm.trans hz).trans (site_parent hg hc z)
  exact hU (mem_wide hg hc hy (h.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])))

/-- The one-M neighbourhood also covers a block centre within half M of the reference site. -/
theorem local_block (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {U S : Finset G'} {x : G} {Y : G'} (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (hU : wide X.g X.T' X.M 1 U ⊆ S) (hx : x ∈ X.sites U)
    (hY : Close X.T (X.T.sitePlace x) (X.g.blockPlace (X.T'.lift Y)) (X.M / 2 : ℝ)) :
    Y ∈ S := by
  have hy := (sites_mem X hg hc _ _).mp hx
  have h := (site_parent hg hc x).symm.trans hY
  exact hU (mem_wide hg hc hy (h.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])))

end SigmaModel.ExpMarginals
