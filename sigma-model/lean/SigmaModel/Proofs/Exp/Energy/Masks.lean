module

public import SigmaModel.Proofs.Exp.Energy.KernelGeometry
public import SigmaModel.Proofs.Loc.Near.FrozenMasks
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! The mask test in midpoint distances, for EnergyLowerAt (L1262, L1277–L1281). -/

public section

open scoped Matrix

namespace SigmaModel.EnergyLowerAt

private theorem midpoint_coord (e f : EdgeOf Lattice) (i : Fin 2) :
    ((edgePlace e - edgePlace f) i : ℝ) / 2 =
      (e.1 i : ℝ) - f.1 i + ((if e.2 = i then 1 else 0) - if f.2 = i then 1 else 0) / 2 := by
  obtain ⟨x, μ⟩ := e
  obtain ⟨y, ν⟩ := f
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    norm_num [edgePlace, unitStep, Pi.single_apply] <;> ring

private theorem midpoint_L1 (e f : EdgeOf Lattice) :
    bondDist (toPlane e.1, e.2) (toPlane f.1, f.2) =
      (|((edgePlace e - edgePlace f) 0 : ℝ)| + |((edgePlace e - edgePlace f) 1 : ℝ)|) / 2 := by
  have h (z : Lattice) (i : Fin 2) : toLattice (toPlane z) i = z i :=
    congrFun (LocSiteSums.toLattice_toPlane z) i
  have h₀ (z : Lattice) : coordInt (toPlane z).1 = z 0 := h z 0
  have h₁ (z : Lattice) : coordInt (toPlane z).2 = z 1 := h z 1
  unfold bondDist
  simp only [h₀, h₁, Int.cast_sub]
  rw [← midpoint_coord e f 0, ← midpoint_coord e f 1, abs_div, abs_div,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem midpoint_compare (e f : EdgeOf Lattice) :
    placeDist (edgePlace e) (edgePlace f) ≤ bondDist (toPlane e.1, e.2) (toPlane f.1, f.2) ∧
      bondDist (toPlane e.1, e.2) (toPlane f.1, f.2) ≤
        2 * placeDist (edgePlace e) (edgePlace f) := by
  rw [midpoint_L1, placeDist]
  let z := edgePlace e - edgePlace f
  have h₀ := ObsTorus.coord_abs_le z 0
  have h₁ := ObsTorus.coord_abs_le z 1
  have hz : euclNorm z ≤ |(z 0 : ℝ)| + |(z 1 : ℝ)| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [sq_abs (z 0 : ℝ), sq_abs (z 1 : ℝ),
      mul_nonneg (abs_nonneg (z 0 : ℝ)) (abs_nonneg (z 1 : ℝ))]
  constructor <;> linarith

variable {G : Type} [AddCommGroup G] (T : Periods G) {n : ℕ}

theorem mask_binary (q : Config G n) (u R : ℝ) (e : EdgeOf G) :
    T.mask R u q e = 0 ∨ T.mask R u q e = 1 := by
  unfold Periods.mask
  split <;> simp

theorem chord_le_two (q : Config G n) (e : EdgeOf G) : ‖T.diff q e‖ ≤ 2 := by
  unfold Periods.diff
  exact (norm_sub_le _ _).trans (by norm_num)

theorem mask_enabled_chord (q : Config G n) {u R : ℝ} (hu : 0 ≤ u) (hR : 0 < R)
    {e : EdgeOf G} (h : T.mask R u q e = 1) (f : EdgeOf G) :
    ‖T.diff q f‖ ≤ u * Real.exp (2 * T.placeDist (T.bondPlace e) (T.bondPlace f) / R) := by
  classical
  have ht : ∀ f : Bond 0, ‖bondDiff (T.extend q) f‖ ≤
      u * Real.exp (bondDist (T.liftBond e) f / R) := by
    unfold Periods.mask at h
    split at h
    · assumption
    · norm_num at h
  obtain ⟨z, hz⟩ := place_shortest T (T.bondPlace e) (T.bondPlace f)
  let fl : EdgeOf Lattice := (T.lift f.1 - z.val, f.2)
  have hproj : T.proj fl.1 = f.1 := by
    have hz' : T.proj z.val = 0 := z.property
    simp [fl, T.proj_lift, hz']
  have hplace : T.placeDist (T.bondPlace e) (T.bondPlace f) =
      placeDist (edgePlace (T.lift e.1, e.2)) (edgePlace fl) := by
    rw [hz]
    have he : edgePlace fl = T.bondPlace f - 2 • z.val := by
      funext i
      simp [fl, Periods.bondPlace, edgePlace]
      ring
    rw [he, placeDist]
    congr 2
    change T.bondPlace e - T.bondPlace f + 2 • z.val =
      T.bondPlace e - (T.bondPlace f - 2 • z.val)
    abel
  have hf := ht (toPlane fl.1, fl.2)
  rw [LocNear.plane_chord, LocSiteSums.toLattice_toPlane, hproj] at hf
  refine hf.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hu)
  apply div_le_div_of_nonneg_right _ hR.le
  rw [hplace]
  exact (midpoint_compare (T.lift e.1, e.2) fl).2

theorem mask_disabled_witness (q : Config G n) {u R : ℝ} (hu : 0 < u) (hR : 0 < R)
    {e : EdgeOf G} (h : T.mask R u q e = 0) :
    ∃ f : EdgeOf G, u < ‖T.diff q f‖ ∧
      T.placeDist (T.bondPlace e) (T.bondPlace f) ≤ R * Real.log (2 / u) ∧
      u ≤ ‖T.diff q f‖ * Real.exp (-T.placeDist (T.bondPlace e) (T.bondPlace f) / R) := by
  classical
  have ht : ¬ ∀ f : Bond 0, ‖bondDiff (T.extend q) f‖ ≤
      u * Real.exp (bondDist (T.liftBond e) f / R) := by
    unfold Periods.mask at h
    split at h
    · norm_num at h
    · assumption
  push Not at ht
  obtain ⟨f, hf⟩ := ht
  let f' : EdgeOf G := (T.proj (toLattice f.1), f.2)
  rw [LocNear.plane_chord] at hf
  change u * Real.exp (bondDist (T.liftBond e) f / R) < ‖T.diff q f'‖ at hf
  have hdist : T.placeDist (T.bondPlace e) (T.bondPlace f') ≤ bondDist (T.liftBond e) f := by
    rw [place_symm T, show f' = T.projEdge (toLattice f.1, f.2) from rfl,
      edge_project_place T, place_symm T]
    refine (place_plane_le T _ _).trans ?_
    have hf' : toPlane (toLattice f.1) = f.1 := by
      obtain ⟨x, y⟩ := f.1
      rfl
    have h' := (midpoint_compare (T.lift e.1, e.2) (toLattice f.1, f.2)).1
    rw [hf'] at h'
    exact h'
  have h₀ := place_nonneg T (T.bondPlace e) (T.bondPlace f')
  have he := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hdist hR.le)
  have htest' : u * Real.exp (T.placeDist (T.bondPlace e) (T.bondPlace f') / R) <
      ‖T.diff q f'‖ := (mul_le_mul_of_nonneg_left he hu.le).trans_lt hf
  refine ⟨f', ?_, ?_, ?_⟩
  · exact (le_mul_of_one_le_right hu.le (Real.one_le_exp (div_nonneg h₀ hR.le))).trans_lt htest'
  · have h₁ := htest'.le.trans (chord_le_two T q f')
    have h₂ : Real.exp (T.placeDist (T.bondPlace e) (T.bondPlace f') / R) ≤ 2 / u :=
      (le_div_iff₀ hu).mpr (by rwa [mul_comm])
    have h₃ := Real.log_le_log (Real.exp_pos _) h₂
    rw [Real.log_exp] at h₃
    exact (div_le_iff₀ hR).mp h₃ |>.trans_eq (mul_comm _ _)
  · rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr htest'.le

theorem sitePlace_dist (x y : G) :
    T.placeDist (T.sitePlace x) (T.sitePlace y) = T.dist x y := by
  apply le_antisymm
  · obtain ⟨w, hw, he⟩ := ObsTorus.exists_shortest T x y
    let z : T.proj.ker := ⟨-w - T.lift x + T.lift y, by simp [hw, T.proj_lift]⟩
    have h := place_le T (T.sitePlace x) (T.sitePlace y) z
    have hz : T.sitePlace x - T.sitePlace y + 2 • z.val = 2 • (-w) := by
      simp only [Periods.sitePlace, z, nsmul_add, nsmul_sub, two_nsmul]
      abel
    rw [hz, eucl_double, ObsTorus.euclNorm_neg, he] at h
    linarith
  · obtain ⟨z, hz⟩ := place_shortest T (T.sitePlace x) (T.sitePlace y)
    have he : T.sitePlace x - T.sitePlace y + 2 • z.val =
        2 • (T.lift x - T.lift y + z.val) := by
      simp only [Periods.sitePlace, nsmul_sub, nsmul_add]
    rw [he, eucl_double] at hz
    have hp : T.proj z.val = 0 := z.property
    have hd := ObsTorus.dist_le T (x := x) (y := y)
      (z := -(T.lift x - T.lift y + z.val)) (by simp [T.proj_lift, hp])
    rw [ObsTorus.euclNorm_neg] at hd
    linarith

theorem fine_dist_le_place (e f : EdgeOf G) :
    T.dist e.1 f.1 ≤ T.placeDist (T.bondPlace e) (T.bondPlace f) + 1 := by
  have h₀ := near_bond_base T e (T.sitePlace f.1)
  have h₁ := near_bond_base T f (T.bondPlace e)
  rw [sitePlace_dist] at h₀
  rw [place_symm T (T.sitePlace f.1), place_symm T (T.bondPlace f)] at h₁
  linarith

theorem scaled_place {G' : Type} [AddCommGroup G'] (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (a b : Lattice) :
    T.placeDist (g.twiceCentre + g.mat *ᵥ a) (g.twiceCentre + g.mat *ᵥ b) =
      g.side * T'.placeDist a b := by
  have he (z : Lattice) :
      (g.twiceCentre + g.mat *ᵥ a) - (g.twiceCentre + g.mat *ᵥ b) +
        2 • (g.mat *ᵥ z) = g.mat *ᵥ (a - b + 2 • z) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
    abel
  have hs : 0 ≤ (g.side : ℝ) := Nat.cast_nonneg _
  apply le_antisymm
  · obtain ⟨z, hz⟩ := place_shortest T' a b
    have hp : T.proj (g.mat *ᵥ z.val) = 0 := (hc _).mpr ⟨_, z.property, rfl⟩
    have h := place_le T (g.twiceCentre + g.mat *ᵥ a) (g.twiceCentre + g.mat *ᵥ b) ⟨_, hp⟩
    change _ ≤ euclNorm (_ - _ + 2 • (g.mat *ᵥ z.val)) / 2 at h
    rw [he, ObsTorus.norm_mat hg] at h
    rw [hz]
    linarith only [h]
  · obtain ⟨z, hz⟩ := place_shortest T (g.twiceCentre + g.mat *ᵥ a)
      (g.twiceCentre + g.mat *ᵥ b)
    obtain ⟨w, hw, hw'⟩ := (hc _).mp (show T.proj z.val = 0 from z.property)
    rw [hw', he, ObsTorus.norm_mat hg] at hz
    rw [hz]
    have h := mul_le_mul_of_nonneg_left (place_le T' a b ⟨w, hw⟩) hs
    linarith only [h]

theorem coarse_bond_dist {G' : Type} [AddCommGroup G'] (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (e f : EdgeOf G') :
    T.placeDist (g.coarsePlace (T'.lift e.1, e.2)) (g.coarsePlace (T'.lift f.1, f.2)) =
      g.side * T'.placeDist (T'.bondPlace e) (T'.bondPlace f) :=
  scaled_place T T' hg hc _ _

end SigmaModel.EnergyLowerAt
