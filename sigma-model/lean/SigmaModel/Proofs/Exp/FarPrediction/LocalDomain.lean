module

public import SigmaModel.Proofs.Exp.CentreMean.Proof
import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-! The unmarked window domain of `FarPrediction` (L1378–L1384). -/

public section

namespace SigmaModel.FarPrediction

open ExpCentreMean
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (o : G')

private theorem not_near_of_close {a : Lattice} {r t : ℝ}
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (h : PlaceWithin X.T r (X.g.blockPlace (X.T'.lift o)) a)
    (hrt : r + t * X.M ≤ 4 * X.M) : ¬ X.Near s.m t a := by
  intro hn
  obtain ⟨k, hk, hd⟩ := hn
  have h' := PlaceWithin.of_dist_le hd
  exact hf ⟨k, hk, (h.trans h').dist_le.trans hrt⟩

private theorem mem_sites_of_parent
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') {x : G}
    (hx : X.T.blockOf X.g X.T' x ∈ s.B) : x ∈ X.sites s.B := by
  classical
  let e := ObsEnergy.blockSiteEquiv hg hc
  obtain ⟨⟨Y, k⟩, rfl⟩ := e.surjective x
  rw [ObsEnergy.blockSiteEquiv_apply] at hx ⊢
  rw [LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y k.property] at hx
  exact Finset.mem_biUnion.mpr ⟨Y, hx, Finset.mem_image.mpr ⟨k, k.property, rfl⟩⟩

theorem free_of_close (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hm : (X.g.side : ℝ) ≤ X.M / 2) {x : G}
    (hx : PlaceWithin X.T (X.M / 2 : ℝ) (X.g.blockPlace (X.T'.lift o))
      (X.T.sitePlace x)) : x ∈ X.free s.B s.m := by
  classical
  refine Finset.mem_filter.mpr ⟨mem_sites_of_parent X s hg hc ?_, ?_⟩
  · exact hB (mem_wide_of_centres hg hc
      ((hx.trans (site_parent_within hg hc x)).mono (by linarith)))
  · exact not_near_of_close X s o hf hx (by linarith [Nat.cast_nonneg (α := ℝ) X.M])

private theorem edge_of_close (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hm : (X.g.side : ℝ) ≤ X.M / 2) (hM : (4 : ℝ) ≤ X.M)
    {e : EdgeOf G}
    (he : PlaceWithin X.T (X.M / 4 : ℝ) (X.g.blockPlace (X.T'.lift o))
      (X.T.bondPlace e)) : e ∈ X.edges s.B := by
  classical
  have hbase : PlaceWithin X.T (X.M / 2 : ℝ) (X.g.blockPlace (X.T'.lift o))
      (X.T.sitePlace e.1) :=
    (he.trans (fine_base_within (T := X.T) e).symm).mono (by linarith)
  have htip : PlaceWithin X.T (X.M / 2 : ℝ) (X.g.blockPlace (X.T'.lift o))
      (X.T.sitePlace (X.T.tip e)) :=
    (he.trans (fine_tip_within (T := X.T) e).symm).mono (by linarith)
  have hb := free_of_close X s o hg hc hB hf hm hbase
  have ht := free_of_close X s o hg hc hB hf hm htip
  have hb' : e.1 ∈ X.sites s.B := (Finset.mem_filter.mp hb).1
  have ht' : X.T.tip e ∈ X.sites s.B := (Finset.mem_filter.mp ht).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb', Finset.mem_univ _⟩, ht'⟩

theorem row_of_close (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hm : (X.g.side : ℝ) ≤ X.M / 2) (hM : (4 : ℝ) ≤ X.M)
    {h : RowOf G ⊕ G'}
    (hh : PlaceWithin X.T (X.M / 4 : ℝ) (X.g.blockPlace (X.T'.lift o))
      (affinePlace X h)) : h ∈ X.rows s.B s.m := by
  classical
  refine Finset.mem_filter.mpr ⟨?_, not_near_of_close X s o hf hh (by linarith)⟩
  cases h with
  | inr Y =>
    apply Finset.mem_disjSum.mpr
    right
    exact ⟨Y, hB (mem_wide_of_centres hg hc (hh.mono (by linarith))), rfl⟩
  | inl r =>
    apply Finset.mem_disjSum.mpr
    left
    have he := edge_of_close X s o hg hc hB hf hm hM (e := r.2) hh
    exact ⟨r, Finset.mem_product.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩

theorem fixed_row_zero (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg)
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    {h : RowOf G ⊕ G'} (hh : PlaceWithin X.T (X.M / 4 : ℝ)
      (X.g.blockPlace (X.T'.lift o)) (affinePlace X h))
    (x : G) (hx : x ∈ X.fixed s.B s.m) : X.rowK h x = 0 := by
  classical
  by_contra hn
  have hnear := hh.trans (rowK_within X hg hc ha hn)
  have hnear' : PlaceWithin X.T (X.M / 2 : ℝ)
      (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace x) :=
    hnear.mono (by linarith [cutRange_le X])
  exact not_near_of_close X s o hf hnear' (by linarith [Nat.cast_nonneg (α := ℝ) X.M])
    (Finset.mem_filter.mp hx).2

theorem row_nonzero_selected (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    {x y : G} (hx : X.T.blockOf X.g X.T' x = o) (hy : X.covK s.B s.m x y ≠ 0)
    {h : RowOf G ⊕ G'} (hn : X.rowK h y ≠ 0) : h ∈ X.rows s.B s.m := by
  have hh := row_near_centre X s hg hc ha hM hx hy hn
  have hside : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  exact row_of_close X s o hg hc hB hf (by linarith) (by linarith) (hh.mono (by linarith))

/-- All precision rows that can contribute to the covariance at a far site are selected. -/
theorem local_gram (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    {x y : G} (hx : X.T.blockOf X.g X.T' x = o) (hy : X.covK s.B s.m x y ≠ 0)
    (z : G) :
    (∑ h ∈ X.rows s.B s.m, X.rowK h y * X.rowK h z) = X.prec y z := by
  classical
  let f (h : RowOf G ⊕ G') := X.rowK h y * X.rowK h z
  have hs : ∀ h ∉ X.rows s.B s.m, f h = 0 := by
    intro h hh
    have hz : X.rowK h y = 0 := by
      by_contra hn
      exact hh (row_nonzero_selected X s o hg hc ha hB hf hM hx hy hn)
    simp [f, hz]
  have hsum : Summable f := summable_of_ne_finset_zero hs
  have hsplit := (hsum.comp_injective Sum.inl_injective).tsum_sum
    (hsum.comp_injective Sum.inr_injective)
  calc
    _ = ∑' h, f h := (tsum_eq_sum hs).symm
    _ = _ := by
      rw [hsplit]
      simp only [f, StepOn.rowK, Sum.elim_inl, Sum.elim_inr, neg_mul_neg,
        StepOn.prec, StepOps.gram, kerMul, kerT]

theorem coarse_edge_of_close (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hm : (X.g.side : ℝ) ≤ X.M / 4) {e : EdgeOf G'}
    (he : PlaceWithin X.T (3 * X.M / 4 : ℝ) (X.g.blockPlace (X.T'.lift o))
      (X.g.coarsePlace (X.T'.lift e.1, e.2))) : e ∈ X.T'.bondsIn s.B := by
  classical
  have hb := he.trans (coarse_base_within (T := X.T) (T' := X.T') hg e).symm
  have ht := he.trans (coarse_tip_within (T := X.T) (T' := X.T') hg hc e).symm
  have hbase := hB (mem_wide_of_centres hg hc (hb.mono (by linarith)))
  have htip := hB (mem_wide_of_centres hg hc (ht.mono (by linarith)))
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbase, Finset.mem_univ _⟩, htip⟩

theorem coarse_chord_of_close (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hm : (X.g.side : ℝ) ≤ X.M / 4) {e : EdgeOf G'}
    (he : PlaceWithin X.T (3 * X.M / 4 : ℝ) (X.g.blockPlace (X.T'.lift o))
      (X.g.coarsePlace (X.T'.lift e.1, e.2))) : ‖X.T'.diff s.V e‖ ≤ 4 * X.u' := by
  classical
  have hb := he.trans (coarse_base_within (T := X.T) (T' := X.T') hg e).symm
  have ht := he.trans (coarse_tip_within (T := X.T) (T' := X.T') hg hc e).symm
  have hbase := mem_wide_of_centres hg hc (M := X.M) (hb.mono (by linarith))
  have htip := mem_wide_of_centres hg hc (M := X.M) (ht.mono (by linarith))
  have hmem : e ∈ X.T'.bondsIn (wide X.g X.T' X.M 1 {o}) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbase, Finset.mem_univ _⟩, htip⟩
  apply (hgood e hmem ?_).le
  intro he'
  apply hf
  refine ⟨Sum.inr (Sum.inr e), he', he.dist_le.trans ?_⟩
  linarith [Nat.cast_nonneg (α := ℝ) X.M]

end SigmaModel.FarPrediction
