module

public import SigmaModel.Statements.Exp.Product
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Lift.FlatScore.BlockMean
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Full-region profiles for KineticExponentIdentity (L1433–L1450, L1467, L1494–L1497)
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical Finset

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem mem_sites_singleton (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (o : G') (x : G) : x ∈ X.sites {o} ↔ X.T.blockOf X.g X.T' x = o := by
  obtain ⟨⟨Y, k⟩, hx⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
  rw [ObsEnergy.blockSiteEquiv_apply] at hx
  have hb := LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y k.property
  constructor
  · intro h
    change x ∈ ({o} : Finset G').biUnion
      (fun Z => X.g.block.image (X.T.siteOf X.g X.T' Z)) at h
    obtain ⟨Z, hz, hk⟩ := mem_biUnion.mp h
    obtain ⟨j, hj, hjx⟩ := mem_image.mp hk
    rw [← hjx, LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Z hj]
    exact mem_singleton.mp hz
  · intro h
    change x ∈ ({o} : Finset G').biUnion
      (fun Z => X.g.block.image (X.T.siteOf X.g X.T' Z))
    have hY : Y = o := by rw [← hb, hx, h]
    exact mem_biUnion.mpr ⟨Y, mem_singleton.mpr hY,
      mem_image.mpr ⟨k, k.property, hx⟩⟩

theorem sites_univ [Fintype G] [Fintype G'] (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') : X.sites Finset.univ = Finset.univ := by
  ext x
  obtain ⟨⟨Y, k⟩, hx⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
  rw [ObsEnergy.blockSiteEquiv_apply] at hx
  simp only [mem_univ, iff_true]
  change x ∈ (Finset.univ : Finset G').biUnion
    (fun Z => X.g.block.image (X.T.siteOf X.g X.T' Z))
  exact mem_biUnion.mpr ⟨Y, mem_univ _, mem_image.mpr ⟨k, k.property, hx⟩⟩

theorem edges_univ [Fintype G] [Fintype G'] (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') : X.edges Finset.univ = Finset.univ := by
  rw [StepOn.edges, sites_univ X hg hc]
  ext e
  simp [Periods.bondsIn]

omit [AddCommGroup G'] in
private theorem cutoff_nonzero {a b z : ℝ} (hab : a < b)
    (h : Bg.descendingCutoff a b z ≠ 0) : z < b := by
  by_contra! hz
  have hq : 1 ≤ (z - a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith)
  exact h (by simp [Bg.descendingCutoff, Real.smoothTransition.one_of_one_le hq])

theorem fine_short {act : Finset (EdgeOf G)} {A : G' → Option Lattice}
    (hu : 0 < X.u) (ht : X.allTests s act A ≠ 0) {e : EdgeOf G} (he : e ∈ X.edges s.B)
    (hm : Sum.inl e ∉ s.m) : ‖X.T.diff s.q e‖ ≤ X.u / 2 := by
  have hp := left_ne_zero_of_mul ht
  have hg := (prod_ne_zero_iff.mp hp) e he
  simp only [hm, ite_false, StepOn.profile, Sum.elim_inl] at hg
  have hsq : (X.u / 4) ^ 2 < (X.u / 2) ^ 2 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).2 (by linarith)
  exact ((sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 (cutoff_nonzero hsq hg)).le

theorem graphMask_eq [Fintype G] (hu : 0 < X.u) {act : Finset (EdgeOf G)} {A : G' → Option Lattice}
    (ht : X.allTests s act A ≠ 0) (he : X.edges s.B = Finset.univ) (E : Finset (EdgeOf G)) :
    X.graphMask s E = if X.T.Short X.u E s.q then 1 else 0 := by
  unfold StepOn.graphMask
  split_ifs with hfar hshort hshort
  · refine prod_eq_one fun e hm => ?_
    have hmark : Sum.inl e ∉ s.m := by
      intro hm'
      apply hfar e hm
      refine ⟨Sum.inl e, hm', ?_⟩
      change X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace e) ≤ 14 * (X.M : ℝ)
      refine (ciInf_le ?_ ⟨0, map_zero _⟩).trans ?_
      · refine ⟨0, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact div_nonneg (ObsTorus.euclNorm_nonneg _) (by norm_num)
      · simp [euclNorm]
    have hc := fine_short X s hu ht (by rw [he]; exact mem_univ e) hmark
    have hsq : (X.u / 2) ^ 2 < X.u ^ 2 :=
      (sq_lt_sq₀ (by positivity) hu.le).2 (by linarith)
    have hq : (‖X.T.diff s.q e‖ ^ 2 - (X.u / 2) ^ 2) /
        (X.u ^ 2 - (X.u / 2) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hc)) (by linarith)
    simp [Bg.descendingCutoff, Real.smoothTransition.zero_of_nonpos hq]
  · exfalso
    apply hshort
    intro e eh
    have hmark : Sum.inl e ∉ s.m := by
      intro hm
      apply hfar e eh
      refine ⟨Sum.inl e, hm, ?_⟩
      change X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace e) ≤ 14 * (X.M : ℝ)
      refine (ciInf_le ?_ ⟨0, map_zero _⟩).trans ?_
      · refine ⟨0, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact div_nonneg (ObsTorus.euclNorm_nonneg _) (by norm_num)
      · simp [euclNorm]
    exact (fine_short X s hu ht (by rw [he]; exact mem_univ e) hmark).trans (by linarith)
  · rfl
  · rfl

end SigmaModel.KineticExponentIdentity

