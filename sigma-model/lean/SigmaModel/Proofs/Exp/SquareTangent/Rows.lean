module

public import SigmaModel.Proofs.Exp.SquareTangent.Geometry
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-!
# Finite row identities for SquareErrorTangent (L1323–L1325, L1363–L1374)
-/

public section

namespace SigmaModel.ExpSquareTangent

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- The linear row acting on all sites of the region. -/
@[expose] noncomputable def regionRow (B : Finset G') (h : RowOf G ⊕ G') (v : G → Amb n) : Amb n :=
  ∑ x ∈ X.sites B, X.rowK h x • v x

private theorem grad_sum (S : Finset G) (f : EdgeOf G) (v : G → Amb n)
    (hbase : f.1 ∈ S) (htip : X.T.tip f ∈ S) :
    ∑ x ∈ S, gradKer X.T.step f x • v x = v (X.T.tip f) - v f.1 := by
  classical
  simp only [gradKer, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Periods.tip] at htip ⊢
  simp [hbase, htip]

theorem fine_regionRow (B : Finset G') (i : Fin 2) (e : EdgeOf G)
    (he : e ∈ X.edges B) (hroot : ∀ f, X.ker.root e f ≠ 0 → f ∈ X.edges B)
    (v : G → Amb n) :
    regionRow X B (.inl (i, e)) v =
      if i = 0 then √X.S.c₀ • (v (X.T.tip e) - v e.1)
      else ∑ f ∈ X.edges B, X.ker.root e f • (v (X.T.tip f) - v f.1) := by
  classical
  have hgrad (f : EdgeOf G) (hf : f ∈ X.edges B) :=
    grad_sum X (X.sites B) f v (Finset.mem_product.mp (Finset.mem_filter.mp hf).1).1
      (Finset.mem_filter.mp hf).2
  by_cases hi : i = 0
  · simp only [regionRow, StepOn.rowK, Sum.elim_inl, rowKer, hi, ite_true, mul_smul,
      ← Finset.smul_sum, hgrad e he]
  · simp only [regionRow, StepOn.rowK, Sum.elim_inl, rowKer, hi, ite_false, kerMul]
    calc
      _ = ∑ x ∈ X.sites B, (∑ f ∈ X.edges B, X.ker.root e f * gradKer X.T.step f x) • v x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [tsum_eq_sum (s := X.edges B) (fun f hf => by
          rw [show X.ker.root e f = 0 from not_not.mp (mt (hroot f) hf), zero_mul])]
      _ = ∑ f ∈ X.edges B, X.ker.root e f • (v (X.T.tip f) - v f.1) := by
        simp only [Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.smul_sum]
        exact Finset.sum_congr rfl fun f hf => by rw [hgrad f hf]

theorem obs_regionRow (B : Finset G') (Y : G') (hY : Y ∈ B)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg)
    (v : G → Amb n) :
    regionRow X B (.inr Y) v = - X.g.mean (fun k => v (X.T.siteOf X.g X.T' Y k)) := by
  classical
  let J := X.g.block.image (X.T.siteOf X.g X.T' Y)
  have hJ : J ⊆ X.sites B := fun x hx => Finset.mem_biUnion.mpr ⟨Y, hY, hx⟩
  unfold regionRow
  rw [← Finset.sum_subset hJ (fun x hx hnot => ?_)]
  · rw [Finset.sum_image]
    · unfold StepGrid.mean
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have he : X.rowK (.inr Y) (X.T.siteOf X.g X.T' Y k) = -X.g.weight k := by
        change -foldKernel X.T'.lift X.T.proj X.O.avg Y (X.T.siteOf X.g X.T' Y k) = _
        rw [havg, ← ObsEnergy.blockSiteEquiv_apply hg hc (Y, ⟨k, hk⟩),
          ObsEnergy.avg_at_site hg hc]
        simp
      rw [he, neg_smul]
    · intro k hk l hl he
      have h := (ObsEnergy.blockSiteEquiv hg hc).injective
        (show ObsEnergy.blockSiteEquiv hg hc (Y, ⟨k, hk⟩) =
          ObsEnergy.blockSiteEquiv hg hc (Y, ⟨l, hl⟩) by
          simpa only [ObsEnergy.blockSiteEquiv_apply] using he)
      exact congrArg (fun p : G' × X.g.block => (p.2 : Lattice)) h
  · have hz : X.rowK (.inr Y) x = 0 := by
      by_contra hn
      have hp := avgRow_parent X hg hc havg hn
      have hm := (sites_iff X hg hc {Y} x).mpr (by simp [hp])
      apply hnot
      simpa [StepOn.sites, sitesOf, J] using hm
    rw [hz, zero_smul]

theorem parentMean {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (V : Config G' n) (Y : G') :
    X.g.mean (fun k => (X.parent V (X.T.siteOf X.g X.T' Y k) : Amb n)) = V Y := by
  unfold StepGrid.mean
  calc
    _ = ∑ k ∈ X.g.block, X.g.weight k • (V Y : Amb n) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      change X.g.weight k • (V (X.T.blockOf X.g X.T' (X.T.siteOf X.g X.T' Y k)) : Amb n) = _
      rw [LiftFlatScore.blockOf_siteOf hg.lawful X.T X.T' hc Y hk]
    _ = _ := by
      rw [← Finset.sum_smul]
      have hs := ObsEnergy.grid_weight_sum hg
      rw [Finset.sum_coe_sort] at hs
      rw [hs, one_smul]

/-- The difference caused by replacing the unit block mean by its normalized direction. -/
@[expose] noncomputable def normalizationRest (q : Config G n) (h : RowOf G ⊕ G') : Amb n :=
  h.elim (fun _ => 0) fun Y =>
    let m := X.g.mean (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n))
    m - ‖m‖⁻¹ • m

private theorem quad_zw_value (B : Finset G') (q : Config G n) (V : Config G' n)
    (r : (Fin 2 × X.edges B) ⊕ B) :
    (X.quad B q V).zw r =
      ∑ t : Fin 2 × X.T'.bondsIn B,
        X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val r) (t.1, t.2.val) •
          (if t.1 = 0 then √X.S.c₀ • X.T'.diff V t.2
            else ∑ f : X.T'.bondsIn B, X.ker.root' t.2 f • X.T'.diff V f) := by
  classical
  simp only [EnergyData.zw, EnergyData.ζ, EnergyData.Long, EnergyData.X',
    StepOn.quad, StepOn.energyIn, Bool.false_eq_true, false_and, ite_false, one_smul]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> rfl

theorem phys_difference {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (B : Finset G') (q : Config G n) (V : Config G' n)
    (h : RowOf G ⊕ G') (hh : h ∈ (Finset.univ ×ˢ X.edges B).disjSum B)
    (hroot : ∀ i e, h = .inl (i, e) → ∀ f, X.ker.root e f ≠ 0 → f ∈ X.edges B) :
    X.phys B q V h - X.phys B (X.parent V) V h =
      regionRow X B h (fun x => (q x : Amb n) - X.parent V x) + normalizationRest X q h := by
  classical
  cases h with
  | inl r =>
    obtain ⟨i, e⟩ := r
    have he : e ∈ X.edges B := (Finset.mem_product.mp (Finset.inl_mem_disjSum.mp hh)).2
    rw [fine_regionRow X B i e he (hroot i e rfl)]
    simp only [normalizationRest, Sum.elim_inl, add_zero, StepOn.phys, dite_eq_left he]
    have hz : (X.quad B q V).zw (Sum.inl (i, ⟨e, he⟩)) =
        (X.quad B (X.parent V) V).zw (Sum.inl (i, ⟨e, he⟩)) := by
      rw [quad_zw_value, quad_zw_value]
    rw [hz, sub_sub_sub_cancel_right]
    by_cases hi : i = 0
    · simp only [EnergyData.X, hi, ite_true, StepOn.quad, StepOn.energyIn, Periods.diff]
      module
    · simp only [EnergyData.X, hi, ite_false, StepOn.quad, StepOn.energyIn, Periods.diff,
        ← Finset.sum_sub_distrib, ← smul_sub]
      rw [Finset.sum_subtype (X.edges B) (fun _ => Iff.rfl) (fun f =>
        X.ker.root e f • ((q (X.T.tip f) : Amb n) - X.parent V (X.T.tip f) -
          ((q f.1 : Amb n) - X.parent V f.1)))]
      refine Finset.sum_congr rfl fun f _ => ?_
      congr 1
      abel
  | inr Y =>
    have hY : Y ∈ B := Finset.inr_mem_disjSum.mp hh
    rw [obs_regionRow X B Y hY hg.lawful hc havg]
    simp only [StepOn.phys, dite_eq_left hY, normalizationRest, Sum.elim_inr]
    have hz : (X.quad B q V).zw (Sum.inr ⟨Y, hY⟩) =
        (X.quad B (X.parent V) V).zw (Sum.inr ⟨Y, hY⟩) := by
      rw [quad_zw_value, quad_zw_value]
    rw [hz, sub_sub_sub_cancel_right]
    simp only [StepOn.quad, StepOn.energyIn]
    change (V Y : Amb n) - X.chosen (fun _ => none) q Y -
      (V Y - X.chosen (fun _ => none) (X.parent V) Y) = _
    have hc₁ : X.chosen (fun _ => none) (X.parent V) Y = V Y := by
      simp [StepOn.chosen, parentMean X hg hc]
    have hmean : X.g.mean (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n) -
        (X.parent V (X.T.siteOf X.g X.T' Y k) : Amb n)) =
        X.g.mean (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)) - (V Y : Amb n) := by
      rw [← parentMean X hg hc V Y]
      simp [StepGrid.mean, smul_sub, Finset.sum_sub_distrib]
    rw [hc₁, hmean]
    simp only [StepOn.chosen]
    abel

end SigmaModel.ExpSquareTangent
