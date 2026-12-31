module

public import SigmaModel.Statements.Obs.Energy
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Obs.Grid.Geometry

/-! Block coordinates and averages on the tori of `PrecisionBounds` (L1239–L1242). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {g : StepGrid} {T : Periods G} {T' : Periods G'}

/-- The offset of a plane site in its own block. -/
theorem offset_mem (hg : g.IsLawful) (z : Lattice) :
    z - g.mat *ᵥ g.index z ∈ g.block := by
  apply (ObsFold.mem_block hg _).mpr
  have h := hg.index_add (z - g.mat *ᵥ g.index z) (g.index z)
  rw [sub_add_cancel] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

private theorem site_coordinates (hg : g.IsLawful) (hT : T.IsCoarse g T')
    (Y : G') (k : g.block) (x : G) (hx : T.siteOf g T' Y k = x) :
    T'.proj (g.index (T.lift x)) = Y ∧ T.lift x - g.mat *ᵥ g.index (T.lift x) = k := by
  have hp : T.proj (T.lift x - (g.mat *ᵥ T'.lift Y + k)) = 0 := by
    rw [map_sub, T.proj_lift, ← Periods.siteOf, hx, sub_self]
  obtain ⟨p, hp, he⟩ := (hT _).mp hp
  have h : T.lift x = (k : Lattice) + g.mat *ᵥ (T'.lift Y + p) := by
    rw [Matrix.mulVec_add, ← he]
    abel
  have hi : g.index (T.lift x) = T'.lift Y + p := by
    rw [h, hg.index_add, (ObsFold.mem_block hg _).mp k.property, zero_add]
  constructor
  · rw [hi, map_add, T'.proj_lift, hp, add_zero]
  · rw [hi, h, add_sub_cancel_right]

/-- A fine site has a unique block and offset, including on tori with short periods. -/
noncomputable def blockSiteEquiv (hg : g.IsLawful) (hT : T.IsCoarse g T') :
    G' × g.block ≃ G := by
  refine Equiv.ofBijective (fun p => T.siteOf g T' p.1 p.2) ⟨?_, ?_⟩
  · rintro ⟨Y, k⟩ ⟨Z, j⟩ h
    obtain ⟨hY, hk⟩ := site_coordinates hg hT Y k _ h
    obtain ⟨hZ, hj⟩ := site_coordinates hg hT Z j _ rfl
    exact Prod.ext (hY.symm.trans hZ) (Subtype.ext (hk.symm.trans hj))
  · intro x
    let i := g.index (T.lift x)
    let Y := T'.proj i
    refine ⟨⟨Y, ⟨T.lift x - g.mat *ᵥ i, offset_mem hg _⟩⟩, ?_⟩
    have h : T'.proj (T'.lift Y - i) = 0 := by
      rw [map_sub, T'.proj_lift, sub_self]
    have hp := (hT _).mpr ⟨_, h, rfl⟩
    rw [Matrix.mulVec_sub] at hp
    change T.proj (g.mat *ᵥ T'.lift Y + (T.lift x - g.mat *ᵥ i)) = x
    rw [show g.mat *ᵥ T'.lift Y + (T.lift x - g.mat *ᵥ i) =
      T.lift x + (g.mat *ᵥ T'.lift Y - g.mat *ᵥ i) by abel]
    rw [map_add, T.proj_lift, hp, add_zero]

/-- The block-site equivalence sends a label and offset to the corresponding site. -/
theorem blockSiteEquiv_apply (hg : g.IsLawful) (hT : T.IsCoarse g T') (p : G' × g.block) :
    blockSiteEquiv hg hT p = T.siteOf g T' p.1 p.2 := by
  unfold blockSiteEquiv
  rfl

open Classical in
/-- The folded average has one block label at each fine site. -/
theorem avg_at_site (hg : g.IsLawful) (hT : T.IsCoarse g T') (Y Z : G') (k : g.block) :
    foldKernel T'.lift T.proj g.avg Y (blockSiteEquiv hg hT (Z, k)) =
      if Z = Y then g.weight k else 0 := by
  classical
  change kerT (foldKernel T'.lift T.proj g.avg) (blockSiteEquiv hg hT (Z, k)) Y = _
  rw [← ObsFold.fold_avg_transpose hg T T' hT]
  let x := blockSiteEquiv hg hT (Z, k)
  obtain ⟨hZ, hk⟩ := site_coordinates hg hT Z k x rfl
  change (∑' t : {z : Lattice // T'.proj z = Y}, g.avg t (T.lift x)) = _
  split_ifs with hy
  · rw [tsum_eq_single ⟨g.index (T.lift x), hZ.trans hy⟩]
    · exact congrArg g.weight hk
    · exact fun t ht => ObsFold.avg_eq_zero_of_index_ne hg
        (fun he => ht (Subtype.ext he.symm))
  · refine (tsum_congr fun t => ?_).trans tsum_zero
    exact ObsFold.avg_eq_zero_of_index_ne hg (fun he =>
      hy (hZ.symm.trans ((congrArg T'.proj he).trans t.property)))

/-- The folded average acts as a finite weighted sum over the offsets of its block. -/
theorem avg_apply (hg : g.IsLawful) (hT : T.IsCoarse g T') (Y : G') (f : G → ℝ)
    (hf : Summable fun x => foldKernel T'.lift T.proj g.avg Y x * f x) :
    (∑' x, foldKernel T'.lift T.proj g.avg Y x * f x) =
      ∑ k : g.block, g.weight k * f (blockSiteEquiv hg hT (Y, k)) := by
  classical
  let e := blockSiteEquiv hg hT
  have hs : Summable (fun p : G' × g.block =>
      foldKernel T'.lift T.proj g.avg Y (e p) * f (e p)) := hf.comp_injective e.injective
  rw [← e.tsum_eq _, hs.tsum_prod]
  simp only [e, avg_at_site, tsum_fintype]
  rw [tsum_eq_single Y]
  · simp
  · intro Z hZ
    simp [hZ]

/-- The average weights are nonnegative. -/
theorem grid_weight_nonneg {A : ℕ → ℝ} (hg : g.IsRegular A) (x : Lattice) :
    0 ≤ g.weight x := by
  apply div_nonneg _ hg.mass_pos.le
  unfold StepGrid.rawWeight
  split
  · exact mul_nonneg (hg.bump.nonneg _) (hg.bump.nonneg _)
  · exact le_rfl

/-- The average weights sum to one over a block. -/
theorem grid_weight_sum {A : ℕ → ℝ} (hg : g.IsRegular A) :
    ∑ k : g.block, g.weight k = 1 := by
  rw [← Finset.sum_subtype g.block (fun _ => Iff.rfl)]
  simp only [StepGrid.weight, ← Finset.sum_div, div_self hg.mass_pos.ne']

/-- Uniform finite box containing the offsets of a block of side `l`. -/
@[expose] def blockBox (l : ℕ) : Finset Lattice :=
  Finset.Icc (fun _ => -(2 * (l : ℤ))) (fun _ => 2 * (l : ℤ))

/-- The number of sites in a block is bounded by that of its coordinate box. -/
theorem block_card_le (hg : g.IsLawful) : Fintype.card g.block ≤ (blockBox g.side).card := by
  rw [Fintype.card_coe]
  apply Finset.card_le_card
  intro k hk
  simp only [blockBox, Finset.mem_Icc, Pi.le_def]
  exact ⟨fun i => (abs_le.mp (ObsGrid.site_coord_abs_le hg hk i)).1,
    fun i => (abs_le.mp (ObsGrid.site_coord_abs_le hg hk i)).2⟩

end SigmaModel.ObsEnergy
