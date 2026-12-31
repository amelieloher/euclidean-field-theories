module

public import SigmaModel.Proofs.Tools.Place.Place
public import SigmaModel.Defs.Exp.Step
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Fold.BlockSupport

/-!
Block membership and finite stencil ranges (L1206–L1208, L1237–L1247, L1471).
Use these lemmas for the sites of a region, wide sets and folded cut kernels.
The arguments adapt Margins.IncidentGeometry and CentreChords.Stencil from this repository.
-/

public section

open scoped Matrix Classical

namespace SigmaModel.Tools

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {g : StepGrid} {T : Periods G} {T' : Periods G'}

/-- Projection commutes with taking the parent block. -/
theorem blockOf_proj (hg : g.IsLawful) (hc : T.IsCoarse g T') (z : Lattice) :
    T.blockOf g T' (T.proj z) = T'.proj (g.index z) := by
  have hp : T.proj (T.lift (T.proj z) - z) = 0 := by simp [T.proj_lift]
  obtain ⟨Y,hY,he⟩ := (hc _).mp hp
  change T'.proj (g.index (T.lift (T.proj z))) = _
  rw [show T.lift (T.proj z) = z + g.mat *ᵥ Y by rw [← he]; abel,
    hg.index_add, map_add, hY, add_zero]

/-- Every site has a block offset in its parent block. -/
theorem siteOf_parent (hg : g.IsLawful) (hc : T.IsCoarse g T')
    (x : G) : ∃ k ∈ g.block, T.siteOf g T' (T.blockOf g T' x) k = x := by
  let z := T.lift x
  let a := g.index z
  let Y := T.blockOf g T' x
  have hY : T'.proj (T'.lift Y - a) = 0 := by
    rw [map_sub, T'.proj_lift]
    change T'.proj a - T'.proj a = 0
    exact sub_self _
  have hp := (hc _).mpr ⟨_,hY,rfl⟩
  refine ⟨z - g.mat *ᵥ a, ObsEnergy.offset_mem hg z, ?_⟩
  change T.proj (g.mat *ᵥ T'.lift Y + (z - g.mat *ᵥ a)) = x
  rw [show g.mat *ᵥ T'.lift Y + (z - g.mat *ᵥ a) =
    z + g.mat *ᵥ (T'.lift Y - a) by rw [Matrix.mulVec_sub]; abel, map_add, hp, add_zero]
  exact T.proj_lift x

/-- The sites of a region are precisely those with parents in the region. -/
theorem mem_sites_iff (hg : g.IsLawful) (hc : T.IsCoarse g T')
    (B : Finset G') (x : G) : x ∈ sitesOf g T T' B ↔ T.blockOf g T' x ∈ B := by
  classical
  simp only [sitesOf, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨Y,hY,k,hk,rfl⟩
    unfold Periods.siteOf
    rw [blockOf_proj hg hc, show g.mat *ᵥ T'.lift Y + k =
      k + g.mat *ᵥ T'.lift Y by abel, hg.index_add,
      (ObsFold.mem_block hg _).mp hk, zero_add, T'.proj_lift]
    exact hY
  · intro h
    obtain ⟨k,hk,he⟩ := siteOf_parent hg hc x
    exact ⟨_,h,k,hk,he⟩

/-- A wide set consists of blocks near at least one of its generating centres. -/
theorem wide_mem_iff (hg : g.IsLawful) (hc : T.IsCoarse g T') (M : ℕ) (t : ℝ)
    (P : Finset G') (Y : G') :
    Y ∈ wide g T' M t P ↔ ∃ Z ∈ P,
      T.placeDist (g.blockPlace (T'.lift Z)) (g.blockPlace (T'.lift Y)) ≤
        t * M + 3 * g.side := by
  have hl : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  simp only [wide, Finset.mem_biUnion, mem_projected_ball, block_place_dist hg T T' hc]
  apply exists_congr
  intro Z
  apply and_congr_right
  intro _
  rw [mul_comm (g.side : ℝ), ← le_div_iff₀ hl, add_div, mul_div_cancel_right₀ _ hl.ne']

variable {O : StepOps Lattice Lattice} {s : ℝ}

/-- A nonzero folded cut fine root entry is within the cut radius. -/
theorem fine_root_range (e f : EdgeOf G) (h : ((O.cut g s).fold T T').root e f ≠ 0) :
    T.placeDist (T.bondPlace e) (T.bondPlace f) ≤ s := by
  classical
  change foldKernel (fun e => (T.lift e.1, e.2))
    (fun e => (T.proj e.1, e.2)) ((O.cut g s).root) e f ≠ 0 at h
  obtain ⟨z, hz, hn⟩ := ObsEnergy.foldKernel_ne_zero h
  have ht : placeDist (edgePlace (T.lift e.1, e.2)) (edgePlace z) ≤ s := by
    by_contra! hl
    exact hn (by simp [StepOps.cut, hl.not_ge])
  rcases z with ⟨z, i⟩
  have hf : f = (T.proj z, i) := hz.symm
  rw [hf, placeDist_symm, bond_place_project, placeDist_symm]
  exact (place_le_zero T _ _).trans ht

/-- A nonzero affine row entry is within the cut radius plus the grid margin. -/
theorem row_range (c₀ : ℝ) (hs : 0 ≤ s) (hc : T.IsCoarse g T') (hg : g.IsLawful)
    (havg : O.avg = g.avg) (h : RowOf G ⊕ G') (x : G)
    (hn : Sum.elim (fun ρ => rowKer T.step c₀ ((O.cut g s).fold T T').root ρ x)
      (fun Y => -((O.cut g s).fold T T').avg Y x) h ≠ 0) :
    T.placeDist (T.sitePlace x) (rowPlace g T T' (Sum.map Prod.snd id h)) ≤ s + g.side + 1 := by
  classical
  cases h with
  | inl r =>
    change rowKer T.step c₀ ((O.cut g s).fold T T').root r x ≠ 0 at hn
    have hz (e : EdgeOf G) (he : gradKer T.step e x ≠ 0) :
        T.placeDist (T.sitePlace x) (T.bondPlace e) ≤ 1 / 2 := by
      rcases ObsEnergy.gradKer_ne_zero he with h | h
      · rw [h, placeDist_symm]; exact bond_place_near_base T e
      · rw [h]; exact fine_tip_place T e
    unfold rowKer at hn
    split_ifs at hn with hi
    · have h := hz r.2 (right_ne_zero_of_mul hn)
      change T.placeDist (T.sitePlace x) (T.bondPlace r.2) ≤ _
      linarith [hs, Nat.cast_nonneg (α := ℝ) g.side]
    · obtain ⟨e, he, hx⟩ := ObsEnergy.kerMul_ne_zero hn
      change T.placeDist (T.sitePlace x) (T.bondPlace r.2) ≤ _
      have h := placeDist_triangle T (T.sitePlace x) (T.bondPlace e) (T.bondPlace r.2)
      rw [placeDist_symm T (T.bondPlace e) (T.bondPlace r.2)] at h
      linarith [hz e hx, fine_root_range (g := g) (T' := T') (O := O) r.2 e he,
        Nat.cast_nonneg (α := ℝ) g.side]
  | inr Y =>
    have ha : foldKernel T'.lift T.proj g.avg Y x ≠ 0 := by
      change -(foldKernel T'.lift T.proj O.avg Y x) ≠ 0 at hn
      simpa [havg] using hn
    obtain ⟨z, hz, hn⟩ := ObsEnergy.foldKernel_ne_zero ha
    have hidx : g.index z = T'.lift Y := by
      by_contra h
      exact hn (ObsFold.avg_eq_zero_of_index_ne hg h)
    have hp : T.blockOf g T' x = Y := by
      rw [← hz, blockOf_proj hg hc, hidx, T'.proj_lift]
    change T.placeDist (T.sitePlace x) (g.blockPlace (T'.lift Y)) ≤ _
    rw [← hp]
    exact (place_near_parent hg T T' hc x).trans (by
      linarith [hs])

section Step

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')

/-- Membership in the sites of a step region is membership of its parent. -/
theorem step_mem_sites_iff (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (x : G) : x ∈ X.sites B ↔ X.T.blockOf X.g X.T' x ∈ B :=
  mem_sites_iff hg hc B x

end Step

end SigmaModel.Tools
