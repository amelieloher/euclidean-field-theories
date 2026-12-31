module

public import SigmaModel.Proofs.Obs.EnergyLower.RootCut

/-! Cut bounds of the isometry maps for EnergyLower (L1262–L1265). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEnergyLower

open ObsTorus ObsFold EnergyLowerAt

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hT : T.IsCoarse g T') {O : StepOps Lattice Lattice}

/-- The fine map sees a coarse base within the cutoff plus one side length. -/
@[expose] noncomputable def mixedDist (g : StepGrid) (T : Periods G) (T' : Periods G')
    (ρ : RowOf G) (r : RowOf G') : ℝ :=
  max 0 (T.dist (rowSite ρ) (T.blockBase g T' (rowSite r)) / g.side - 1)

include hg hT in
theorem fine_map_cut {c B s : ℝ} (hc : 0 ≤ c) (h : O.IsBounded g c B)
    (hi : O.IsCovariant g) :
    CutBounds (mixedDist g T T') (fun ρ r => (O.fold T T').isoM (Sum.inl ρ) r)
      (fun ρ r => ((O.trunc g s).fold T T').isoM (Sum.inl ρ) r)
      c (B / g.side) (B * g.side) (s / g.side) := by
  let P := fineSites T T' hg hT
  let Q := coarseSites T'
  let d (ρ r : RowOf Lattice) := g.centreDist (rowSite ρ) (rowSite r) / g.side
  let K (ρ r : RowOf Lattice) := O.isoM (Sum.inl ρ) r
  have hl : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have he : (fun ρ r => (O.trunc g s).isoM (Sum.inl ρ) r) =
      restrictKernel (fun ρ r => d ρ r ≤ s / g.side) K := by
    funext ρ r
    simp only [StepOps.trunc, Sum.elim_inl, restrictKernel, d, K, div_le_div_iff_of_pos_right hl]
    rfl
  change CutBounds _ (P.rows.fold Q.rows K)
    (P.rows.fold Q.rows (fun ρ r => (O.trunc g s).isoM (Sum.inl ρ) r)) _ _ _ _
  rw [he]
  apply cut_bounds P.rows Q.rows hc (fun _ _ => div_nonneg (Real.sqrt_nonneg _) hl.le)
  · intro ρ r
    change max 0 (T.dist (T.proj (rowSite ρ))
      (T.blockBase g T' (T'.proj (rowSite r))) / g.side - 1) ≤ d ρ r
    unfold Periods.blockBase
    rw [base_project hT]
    have h := (dist_sub_le T (rowSite ρ) (g.mat *ᵥ rowSite r)).trans
      (base_displacement hg (rowSite ρ) (rowSite r))
    apply max_le (div_nonneg (Real.sqrt_nonneg _) hl.le)
    have hh := div_le_div_of_nonneg_right h hl.le
    rw [add_div, div_self hl.ne'] at hh
    exact sub_le_iff_le_add.mpr hh
  · intro γ ρ r
    rcases ρ with ⟨i, x, j⟩
    change O.isoM (Sum.inl (i, (g.mat *ᵥ γ.val + x, j)))
      (r.1, (γ.val + r.2.1, r.2.2)) = _
    rw [add_comm (g.mat *ᵥ γ.val) x, add_comm γ.val r.2.1]
    exact hi.isoM_shift γ i x j r
  · intro γ ρ r
    change g.centreDist (g.mat *ᵥ γ.val + rowSite ρ) (γ.val + rowSite r) / g.side = _
    rw [add_comm (g.mat *ᵥ γ.val), add_comm γ.val, ObsIsometry.centreDist_translate]
    rfl
  · exact h.isoM_fine

include hg in
theorem coarse_map_cut {c₀ c B s : ℝ} (hc : 0 ≤ c) (h : O.IsBounded g c B)
    (hex : O.IsExact unitStep unitStep c₀) {ε' : EdgeCoef} (he' : O.root' = edgeKer ε') :
    CutBounds (fun Y (r : RowOf G') => T'.dist Y (rowSite r))
      (fun Y r => (O.fold T T').isoM (Sum.inr Y) r)
      (fun Y r => ((O.trunc g s).fold T T').isoM (Sum.inr Y) r)
      c B B (s / g.side) := by
  let Q := coarseSites T'
  let d (Y : Lattice) (r : RowOf Lattice) := euclNorm (Y - rowSite r)
  let K (Y : Lattice) (r : RowOf Lattice) := O.isoM (Sum.inr Y) r
  have hl : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have he : (fun Y r => (O.trunc g s).isoM (Sum.inr Y) r) =
      restrictKernel (fun Y r => d Y r ≤ s / g.side) K := by
    funext Y r
    simp only [StepOps.trunc, Sum.elim_inr, restrictKernel, d, K, le_div_iff₀ hl,
      mul_comm (euclNorm _)]
    rfl
  change CutBounds _ (Q.fold Q.rows K)
    (Q.fold Q.rows (fun Y r => (O.trunc g s).isoM (Sum.inr Y) r)) _ _ _ _
  rw [he]
  apply cut_bounds Q Q.rows hc (fun _ _ => euclNorm_nonneg _)
  · intro Y r
    exact dist_sub_le T' Y (rowSite r)
  · have hk : K = kerT (rowKer unitStep c₀ O.root') :=
      funext fun Y => funext fun r => hex.isoM_coarse Y r
    rw [hk]
    have hroot : Q.edges.Invariant Q.edges O.root' := by
      rw [he']
      exact edge_root_invariant Q (fun γ => γ.val) (fun _ _ => rfl) ε'
    exact (row_invariant Q hroot
      (grad_invariant Q T'.proj.ker.subtype (fun _ _ => rfl))).transpose
  · intro γ Y r
    change euclNorm (γ.val + Y - (γ.val + rowSite r)) = _
    simp
  · exact h.isoM_coarse

include hg in
theorem defect_map_cut {c B s : ℝ} (hc : 0 ≤ c) (h : O.IsBounded g c B)
    (hi : O.IsCovariant g) :
    CutBounds (fun h r => T'.dist (Sum.elim rowSite id h) (rowSite r))
      (O.fold T T').isoN ((O.trunc g s).fold T T').isoN c B B (s / g.side) := by
  let Q := coarseSites T'
  let d (h : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) :=
    euclNorm (Sum.elim rowSite id h - rowSite r)
  have hl : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have he : (O.trunc g s).isoN =
      restrictKernel (fun h r => d h r ≤ s / g.side) O.isoN := by
    funext h r
    simp only [StepOps.trunc, restrictKernel, d, le_div_iff₀ hl, mul_comm (euclNorm _)]
  change CutBounds _ ((Q.rows.sum Q).fold Q.rows O.isoN)
    ((Q.rows.sum Q).fold Q.rows (O.trunc g s).isoN) _ _ _ _
  rw [he]
  apply cut_bounds (Q.rows.sum Q) Q.rows hc (fun _ _ => euclNorm_nonneg _)
  · intro h r
    cases h with
    | inl h => exact dist_sub_le T' (rowSite h) (rowSite r)
    | inr Y => exact dist_sub_le T' Y (rowSite r)
  · intro γ h r
    cases h with
    | inl h =>
      change O.isoN (Sum.inl (h.1, (γ.val + h.2.1, h.2.2)))
        (r.1, (γ.val + r.2.1, r.2.2)) = _
      rw [add_comm γ.val h.2.1, add_comm γ.val r.2.1]
      exact hi.isoN_shift γ h r
    | inr Y =>
      change O.isoN (Sum.inr (γ.val + Y)) (r.1, (γ.val + r.2.1, r.2.2)) = _
      rw [add_comm γ.val Y, add_comm γ.val r.2.1]
      exact hi.isoN_shift' γ Y r
  · intro γ h r
    cases h with
    | inl h =>
      change euclNorm (γ.val + rowSite h - (γ.val + rowSite r)) = _
      simp
    | inr Y =>
      change euclNorm (γ.val + Y - (γ.val + rowSite r)) = _
      simp
  · exact h.isoN

end SigmaModel.ObsEnergyLower

