module

public import SigmaModel.Proofs.Exp.IntegralBase.Wide
public import SigmaModel.Proofs.Exp.IntegralBase.TorusPlace
public import SigmaModel.Proofs.Exp.IntegralBase.InputLocal
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Fold.BlockSupport
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Exact stencil readout for SelectionIntegralBase, L1237–L1248 and L1501. -/

public section

namespace SigmaModel.IntegralBase

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G')

private theorem exists_ne_zero_of_tsum_ne_zero {ι : Type*} {f : ι → ℝ}
    (h : ∑' i, f i ≠ 0) : ∃ i, f i ≠ 0 := by
  by_contra! h'
  exact h (by simp [h'])

theorem root_place_support (e f : EdgeOf G) (h : X.ker.root e f ≠ 0) :
    X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) ≤ cutRange X.M := by
  change (∑' z : {z : EdgeOf Lattice // X.T.projEdge z = f},
    X.cutO.root (X.T.lift e.1,e.2) z) ≠ 0 at h
  obtain ⟨z, hz⟩ := exists_ne_zero_of_tsum_ne_zero h
  have hcut : placeDist (edgePlace (X.T.lift e.1,e.2)) (edgePlace z.val) ≤ cutRange X.M := by
    by_contra! hh
    exact hz (by simp [StepData.cutO, StepOps.cut, hh])
  rw [← z.property, torus_place_symm X.T, bondPlace_proj]
  change X.T.placeDist (edgePlace z.val) (edgePlace (X.T.lift e.1,e.2)) ≤ _
  rw [torus_place_symm X.T]
  exact (torus_place_shift X.T _ _ 0 0 (map_zero _) (map_zero _)).trans (by simpa using hcut)

theorem isoM_place_support (hc : X.T.IsCoarse X.g X.T') (ρ : RowOf G ⊕ G')
    (r : RowOf G') (h : X.ker.isoM ρ r ≠ 0) :
    X.T.placeDist (rowPlace X.g X.T X.T' (Sum.map Prod.snd id ρ))
      (X.g.coarsePlace (X.T'.lift r.2.1, r.2.2)) ≤ cutRange X.M := by
  let liftG := fun e : EdgeOf G => (X.T.lift e.1,e.2)
  let liftG' := fun e : EdgeOf G' => (X.T'.lift e.1,e.2)
  let liftρ := Sum.map (Prod.map id liftG) X.T'.lift ρ
  change (∑' z : {z : RowOf Lattice // Prod.map id X.T'.projEdge z = r},
    X.cutO.isoM liftρ z) ≠ 0 at h
  obtain ⟨z,hz⟩ := exists_ne_zero_of_tsum_ne_zero h
  have hcut : placeDist (Sum.elim (fun a => edgePlace a.2) X.g.blockPlace liftρ)
      (X.g.coarsePlace z.val.2) ≤ cutRange X.M := by
    by_contra! hh
    exact hz (by simp [StepData.cutO, StepOps.cut, hh])
  have he : X.T'.projEdge z.val.2 = r.2 := congrArg Prod.snd z.property
  have hr : X.g.coarsePlace (X.T'.lift r.2.1,r.2.2) =
      X.g.coarsePlace (X.T'.lift (X.T'.proj z.val.2.1),z.val.2.2) := by
    rw [← he]
    rfl
  have hρ : rowPlace X.g X.T X.T' (Sum.map Prod.snd id ρ) =
      Sum.elim (fun a => edgePlace a.2) X.g.blockPlace liftρ := by
    cases ρ <;> rfl
  rw [hρ, hr, torus_place_symm X.T, coarsePlace_proj X.T X.g X.T' hc,
    torus_place_symm X.T]
  exact (torus_place_shift X.T _ _ 0 0 (map_zero _) (map_zero _)).trans (by simpa using hcut)

theorem site_bond_base (e : EdgeOf G) :
    X.T.placeDist (X.T.bondPlace e) (X.T.sitePlace e.1) ≤ 1 / 2 := by
  exact (torus_place_shift X.T _ _ 0 0 (map_zero _) (map_zero _)).trans
    (by simpa [Periods.bondPlace, Periods.sitePlace] using (place_bond_base (X.T.lift e.1,e.2)).le)

theorem site_bond_tip (e : EdgeOf G) :
    X.T.placeDist (X.T.bondPlace e) (X.T.sitePlace (X.T.tip e)) ≤ 1 / 2 := by
  let z := X.T.lift e.1 + unitStep e.2
  have hz : X.T.proj z = X.T.tip e := by simp [z, Periods.tip, Periods.step, X.T.proj_lift]
  rw [← hz, torus_place_symm X.T, sitePlace_proj]
  have h : placeDist (2 • z) (X.T.bondPlace e) = 1 / 2 := by
    rcases e with ⟨x,i⟩
    fin_cases i <;> norm_num [placeDist, euclNorm, z, Periods.bondPlace, edgePlace,
      unitStep, Pi.single_apply, two_nsmul]
  exact (torus_place_shift X.T _ _ 0 0 (map_zero _) (map_zero _)).trans
    (by simpa using h.le)

theorem site_block_distance (hg : X.g.IsLawful) (Y : G') {k : Lattice} (hk : k ∈ X.g.block) :
    X.T.placeDist (X.g.blockPlace (X.T'.lift Y)) (X.T.sitePlace (X.T.siteOf X.g X.T' Y k)) ≤
      X.g.side := by
  rw [Periods.siteOf, torus_place_symm X.T, sitePlace_proj]
  let z := X.g.mat *ᵥ X.T'.lift Y + k
  have hz : X.g.index z = X.T'.lift Y := by
    rw [show z = k + X.g.mat *ᵥ X.T'.lift Y by dsimp [z]; abel,
      hg.index_add, (ObsFold.mem_block hg k).mp hk, zero_add]
  have h := lifted_parent X.g hg z
  rw [hz] at h
  refine (torus_place_shift X.T _ _ 0 0 (map_zero _) (map_zero _)).trans ?_
  simpa only [nsmul_zero, add_zero] using h

private theorem grad_support (e : EdgeOf G) (x : G)
    (h : gradKer X.T.step e x ≠ 0) : x = e.1 ∨ x = X.T.tip e := by
  by_contra! hn
  exact h (by simp [gradKer, hn.1, show x ≠ e.1 + X.T.step e.2 from hn.2])

theorem rowK_place_support (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (ρ : RowOf G ⊕ G') (x : G)
    (h : X.rowK ρ x ≠ 0) :
    X.T.placeDist (rowPlace X.g X.T X.T' (Sum.map Prod.snd id ρ)) (X.T.sitePlace x) ≤
      (cutRange X.M : ℝ) + X.g.side + 1 := by
  classical
  cases ρ with
  | inl r =>
    change rowKer X.T.step X.S.c₀ X.ker.root r x ≠ 0 at h
    change X.T.placeDist (X.T.bondPlace r.2) (X.T.sitePlace x) ≤ _
    unfold rowKer at h
    split at h
    · have h' : gradKer X.T.step r.2 x ≠ 0 := right_ne_zero_of_mul h
      rcases grad_support X r.2 x h' with rfl | rfl
      · exact (site_bond_base X r.2).trans (by
          linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M), Nat.cast_nonneg (α := ℝ) X.g.side])
      · exact (site_bond_tip X r.2).trans (by
          linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M), Nat.cast_nonneg (α := ℝ) X.g.side])
    · obtain ⟨f,hf⟩ := exists_ne_zero_of_tsum_ne_zero h
      have hc1 := root_place_support X r.2 f (left_ne_zero_of_mul hf)
      have hc2 : X.T.placeDist (X.T.bondPlace f) (X.T.sitePlace x) ≤ 1/2 := by
        rcases grad_support X f x (right_ne_zero_of_mul hf) with rfl | rfl
        · exact site_bond_base X f
        · exact site_bond_tip X f
      exact (torus_place_triangle X.T _ _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])
  | inr Y =>
    change -X.ker.avg Y x ≠ 0 at h
    obtain ⟨⟨Z,k⟩, hZ⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
    subst x
    have he : X.ker.avg Y (ObsEnergy.blockSiteEquiv hg hc (Z,k)) =
        if Z = Y then X.g.weight k else 0 := by
      change foldKernel X.T'.lift X.T.proj X.O.avg Y _ = _
      rw [havg]
      exact ObsEnergy.avg_at_site hg hc Y Z k
    rw [he] at h
    have hYZ : Z = Y := by by_contra! hh; simp [hh] at h
    subst Z
    change X.T.placeDist (X.g.blockPlace (X.T'.lift Y))
      (X.T.sitePlace (ObsEnergy.blockSiteEquiv hg hc (Y,k))) ≤ _
    rw [ObsEnergy.blockSiteEquiv_apply]
    exact (site_block_distance X hg Y k.property).trans (by
          linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M), Nat.cast_nonneg (α := ℝ) X.g.side])

theorem block_parent_distance (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (x : G) :
    X.T.placeDist (X.g.blockPlace (X.T'.lift (X.T.blockOf X.g X.T' x))) (X.T.sitePlace x) ≤
      X.g.side := by
  obtain ⟨⟨Y,k⟩, he⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
  rw [ObsEnergy.blockSiteEquiv_apply] at he
  subst x
  rw [blockOf_siteOf X.g X.T X.T' hg hc Y k.property]
  exact site_block_distance X hg Y k.property

theorem parent_wide_of_near_block (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 0 < X.M) (ρ : ℝ) (x : G) (o : G')
    (h : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace x) ≤ ρ * X.M) :
    X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M (ρ+1) {o} := by
  have hM' : (0 : ℝ) < X.M := by exact_mod_cast hM
  have hi : X.T.placeDist (X.T.sitePlace x) (X.g.blockPlace (X.T'.lift o)) <
      (ρ+1) * X.M := by
    rw [torus_place_symm X.T]
    linarith
  let _ : Nonempty {p : Lattice // X.T.proj p = 0} := ⟨⟨0,map_zero _⟩⟩
  obtain ⟨p,hp⟩ := exists_lt_of_ciInf_lt
    (f := fun p : {p : Lattice // X.T.proj p = 0} => euclNorm
      (X.T.sitePlace x - X.g.blockPlace (X.T'.lift o) + 2 • p.val)/2) (by exact hi)
  let z := X.T.lift x + p.val
  have hz : X.T.proj z = x := by simp [z,X.T.proj_lift,p.property]
  have hp' : placeDist (2 • z) (X.g.blockPlace (X.T'.lift o)) < (ρ+1) * X.M := by
    unfold placeDist
    convert hp using 2
    simp [z, Periods.sitePlace]
    abel
  have ht := place_triangle (X.g.blockPlace (X.g.index z)) (2 • z)
    (X.g.blockPlace (X.T'.lift o))
  rw [place_symm (X.g.blockPlace (X.g.index z)) (2 • z)] at ht
  have h4 := lifted_parent X.g hg z
  have hside : (0 : ℝ) ≤ X.g.side := by positivity
  have h5 : placeDist (X.g.blockPlace (X.g.index z)) (X.g.blockPlace (X.T'.lift o)) ≤
      (ρ+1) * X.M + 3 * X.g.side := by linarith
  rw [← hz, blockOf_proj X.g X.T X.T' hg hc]
  exact wide_of_centre X.g hg X.T' X.M (ρ+1) o (X.g.index z) h5

theorem fine_anchor_distance (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (e : EdgeOf G) (o : G') (h : endWeight X.g X.T X.T' e o ≠ 0) :
    X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.bondPlace e) ≤ X.g.side + 1 / 2 := by
  classical
  have he : X.T.blockOf X.g X.T' e.1 = o ∨ X.T.blockOf X.g X.T' (X.T.tip e) = o := by
    by_contra! hn
    exact h (by simp [endWeight, hn.1, hn.2])
  rcases he with he | he
  · have h1 := block_parent_distance X hg hc e.1
    rw [he] at h1
    rw [torus_place_symm X.T]
    exact (torus_place_triangle X.T _ _ _).trans (by
      rw [torus_place_symm X.T (X.T.sitePlace e.1)]
      linarith [site_bond_base X e])
  · have h1 := block_parent_distance X hg hc (X.T.tip e)
    rw [he] at h1
    rw [torus_place_symm X.T]
    exact (torus_place_triangle X.T _ _ _).trans (by
      rw [torus_place_symm X.T (X.T.sitePlace (X.T.tip e))]
      linarith [site_bond_tip X e])

private theorem abs_half (x : ℝ) : |x| / 2 = |x / 2| := by
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem plane_bondDist (e f : Bond 0) :
    placeDist (edgePlace (toLattice e.1,e.2)) (edgePlace (toLattice f.1,f.2)) ≤
      bondDist e f := by
  unfold placeDist
  refine (div_le_div_of_nonneg_right (ObsLoads.euclNorm_le_stepNorm _) (by norm_num)).trans ?_
  unfold stepNorm bondDist edgePlace
  simp only [Nat.cast_add, Nat.cast_natAbs, Pi.sub_apply, Int.cast_sub, toLattice]
  rcases e with ⟨x,i⟩
  rcases f with ⟨y,j⟩
  fin_cases i <;> fin_cases j <;> simp [unitStep] <;>
    rw [add_div] <;> apply add_le_add <;>
    rw [abs_half] <;>
    refine le_of_eq (congrArg abs ?_) <;> ring

theorem lift_mask_distance (e : EdgeOf G) (f : Bond 0) :
    X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace (X.T.projEdge (toLattice f.1,f.2))) ≤
      bondDist (X.T.liftBond e) f := by
  rw [torus_place_symm X.T, bondPlace_proj, torus_place_symm X.T]
  refine (torus_place_shift X.T _ _ 0 0 (map_zero _) (map_zero _)).trans ?_
  have h := plane_bondDist (X.T.liftBond e) f
  simpa [Periods.liftBond, Periods.bondPlace, LocSiteSums.toLattice_toPlane] using h

theorem mask_q_congr_near (s : StepState n G G') (q' : Config G n) (e : EdgeOf G)
    (hR : 0 < X.S.rStar) (hu : 0 < X.u) (r : ℝ)
    (hr : X.S.rStar * Real.log (2 / X.u) + 1 ≤ r)
    (h : ∀ x, X.T.placeDist (X.T.bondPlace e) (X.T.sitePlace x) ≤ r → q' x = s.q x) :
    X.T.mask X.S.rStar X.u q' e = X.T.mask X.S.rStar X.u s.q e := by
  apply mask_q_congr X s q' e hR hu
  intro f hf
  let f' := X.T.projEdge (toLattice f.1,f.2)
  have hh := lift_mask_distance X e f
  have h1 := site_bond_base X f'
  have h2 := site_bond_tip X f'
  have he : X.T.proj (toLattice f.tip) = X.T.tip f' := LocSiteSums.planeTip_proj X.T f
  change q' f'.1 = s.q f'.1 ∧ q' (X.T.proj (toLattice f.tip)) = s.q (X.T.proj (toLattice f.tip))
  rw [he]
  exact ⟨h _ ((torus_place_triangle X.T _ _ _).trans (by linarith)),
    h _ ((torus_place_triangle X.T _ _ _).trans (by linarith))⟩

private theorem plane_coarse_tip (g : StepGrid) (hg : g.IsLawful) (e : EdgeOf Lattice) :
    placeDist (g.coarsePlace e) (g.blockPlace (e.1 + unitStep e.2)) = g.side / 2 := by
  have h : g.coarsePlace e - g.blockPlace (e.1 + unitStep e.2) =
      -(g.coarsePlace e - g.blockPlace e.1) := by
    unfold StepGrid.coarsePlace StepGrid.blockPlace
    have h' : edgePlace e = 2 • e.1 + unitStep e.2 := by
      funext i; simp [edgePlace,two_mul]
    rw [h', Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul]
    funext i
    simp [two_mul]
    abel
  unfold placeDist
  rw [h, ObsLoads.euclNorm_neg]
  exact place_coarse_base g hg e

theorem coarse_anchor_distance (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (f : EdgeOf G') (o : G') (h : coarseEndWeight X.T' f o ≠ 0) :
    X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.g.coarsePlace (X.T'.lift f.1,f.2)) ≤
      X.g.side / 2 := by
  classical
  have he : f.1 = o ∨ X.T'.tip f = o := by
    by_contra! hn
    exact h (by simp [coarseEndWeight,hn.1,hn.2])
  rw [torus_place_symm X.T]
  rcases he with rfl | he
  · exact (torus_place_shift X.T _ _ 0 0 (map_zero _) (map_zero _)).trans
      (by simpa using (place_coarse_base X.g hg (X.T'.lift f.1,f.2)).le)
  · rw [← he, torus_place_symm X.T]
    have hY : X.T'.tip f = X.T'.proj (X.T'.lift f.1 + unitStep f.2) := by
      simp [Periods.tip, Periods.step, X.T'.proj_lift]
    rw [hY, blockPlace_proj X.T X.g X.T' hc, torus_place_symm X.T]
    exact (torus_place_shift X.T _ _ 0 0 (map_zero _) (map_zero _)).trans
      (by simpa using (plane_coarse_tip X.g hg (X.T'.lift f.1,f.2)).le)

end SigmaModel.IntegralBase




