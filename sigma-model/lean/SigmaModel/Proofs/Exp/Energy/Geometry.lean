module

public import SigmaModel.Defs.Exp.Opened
public import SigmaModel.Proofs.Obs.TorusStep.Grid
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Obs.Grid.IndexSpread

/-!
# Place distances for EnergyLowerAt (L1228–L1237, L1277)

Use the Euclidean metric on twice the fine coordinates, with periods doubled.
-/

public section

open scoped Matrix

namespace SigmaModel.EnergyLowerAt

variable {G : Type} [AddCommGroup G] (T : Periods G)

private theorem place_bdd (a b : Lattice) :
    BddBelow (Set.range fun z : T.proj.ker => euclNorm (a - b + 2 • z.val) / 2) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact div_nonneg (ObsTorus.euclNorm_nonneg _) two_pos.le

theorem place_le (a b : Lattice) (z : T.proj.ker) :
    T.placeDist a b ≤ euclNorm (a - b + 2 • z.val) / 2 :=
  ciInf_le (place_bdd T a b) z

theorem place_nonneg (a b : Lattice) : 0 ≤ T.placeDist a b := by
  have : Nonempty {z : Lattice // T.proj z = 0} := ⟨⟨0, map_zero _⟩⟩
  exact le_ciInf fun _ => div_nonneg (ObsTorus.euclNorm_nonneg _) two_pos.le

theorem place_self (a : Lattice) : T.placeDist a a = 0 := by
  apply le_antisymm _ (place_nonneg T a a)
  simpa [euclNorm] using place_le T a a 0

theorem place_triangle (a b c : Lattice) :
    T.placeDist a c ≤ T.placeDist a b + T.placeDist b c := by
  have : Nonempty {z : Lattice // T.proj z = 0} := ⟨⟨0, map_zero _⟩⟩
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro z
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  apply le_ciInf
  intro w
  rw [sub_le_iff_le_add]
  let t : T.proj.ker := ⟨z.val + w.val, by simp [z.property, w.property]⟩
  refine (place_le T a c t).trans ?_
  have e : a - c + 2 • t.val =
      (a - b + 2 • z.val) + (b - c + 2 • w.val) := by
    dsimp [t]
    rw [nsmul_add]
    abel
  rw [e]
  linarith only [ObsTorus.euclNorm_add_le (a - b + 2 • z.val) (b - c + 2 • w.val)]

theorem place_symm (a b : Lattice) : T.placeDist a b = T.placeDist b a := by
  have h (a b : Lattice) : T.placeDist a b ≤ T.placeDist b a := by
    have : Nonempty {z : Lattice // T.proj z = 0} := ⟨⟨0, map_zero _⟩⟩
    apply le_ciInf
    intro z
    let t : T.proj.ker := ⟨-z.val, by simp [z.property]⟩
    refine (place_le T a b t).trans ?_
    have e : a - b + 2 • t.val = -(b - a + 2 • z.val) := by
      dsimp [t]
      simp only [two_nsmul]
      abel
    rw [e, ObsTorus.euclNorm_neg]
  exact le_antisymm (h a b) (h b a)

theorem place_shift (a b : Lattice) (z : T.proj.ker) :
    T.placeDist (a + 2 • z.val) b = T.placeDist a b := by
  have h (a : Lattice) (z : T.proj.ker) :
      T.placeDist (a + 2 • z.val) b ≤ T.placeDist a b := by
    have : Nonempty {w : Lattice // T.proj w = 0} := ⟨⟨0, map_zero _⟩⟩
    apply le_ciInf
    intro w
    let t : T.proj.ker := ⟨w.val - z.val, by
      have hz : T.proj z.val = 0 := z.property
      simp [w.property, hz]⟩
    refine (place_le T _ _ t).trans ?_
    have e : a + 2 • z.val - b + 2 • t.val = a - b + 2 • w.val := by
      dsimp [t]
      rw [nsmul_sub]
      abel
    rw [e]
  apply le_antisymm (h a z)
  have hh := h (a + 2 • z.val) (-z)
  have he : a + 2 • z.val + 2 • (-z : T.proj.ker).val = a := by
    simp only [AddSubgroup.coe_neg, two_nsmul]
    abel
  rw [he] at hh
  exact hh

theorem place_plane_le (a b : Lattice) : T.placeDist a b ≤ placeDist a b := by
  simpa [placeDist] using place_le T a b 0

private def sqLength (a : Lattice) : ℕ := (a 0).natAbs ^ 2 + (a 1).natAbs ^ 2

private theorem eucl_sqLength (a : Lattice) : euclNorm a = √(sqLength a : ℝ) := by
  unfold euclNorm sqLength
  push_cast
  simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem place_shortest (a b : Lattice) :
    ∃ z : T.proj.ker, T.placeDist a b = euclNorm (a - b + 2 • z.val) / 2 := by
  classical
  let f (z : T.proj.ker) := sqLength (a - b + 2 • z.val)
  have hf : ∃ k, ∃ z, f z = k := ⟨f 0, 0, rfl⟩
  obtain ⟨z, hz⟩ := Nat.find_spec hf
  refine ⟨z, le_antisymm (place_le T a b z) ?_⟩
  have : Nonempty {w : Lattice // T.proj w = 0} := ⟨⟨0, map_zero _⟩⟩
  apply le_ciInf
  intro w
  have hw : f z ≤ f w := hz.trans_le (Nat.find_min' hf ⟨w, rfl⟩)
  rw [eucl_sqLength, eucl_sqLength]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hw)) two_pos.le

theorem place_shift_right (a b : Lattice) (z : T.proj.ker) :
    T.placeDist a (b + 2 • z.val) = T.placeDist a b := by
  rw [place_symm T a _, place_shift, place_symm]

theorem edgePlace_add (e : EdgeOf Lattice) (v : Lattice) :
    edgePlace (e.1 + v, e.2) = edgePlace e + 2 • v := by
  funext i
  simp [edgePlace]
  ring

theorem blockPlace_add (g : StepGrid) (Y v : Lattice) :
    g.blockPlace (Y + v) = g.blockPlace Y + 2 • (g.mat *ᵥ v) := by
  funext i
  simp [StepGrid.blockPlace, Matrix.mulVec_add]
  ring

theorem coarsePlace_add (g : StepGrid) (f : EdgeOf Lattice) (v : Lattice) :
    g.coarsePlace (f.1 + v, f.2) = g.coarsePlace f + 2 • (g.mat *ᵥ v) := by
  unfold StepGrid.coarsePlace
  rw [edgePlace_add, Matrix.mulVec_add, Matrix.mulVec_smul]
  funext i
  simp
  ring

theorem plaquettePlace_add (g : StepGrid) (Y v : Lattice) :
    g.plaquettePlace (Y + v) = g.plaquettePlace Y + 2 • (g.mat *ᵥ v) := by
  have he : (fun ν => 2 * (Y + v) ν + 1) = (fun ν => 2 * Y ν + 1) + 2 • v := by
    funext i
    simp
    ring
  unfold StepGrid.plaquettePlace
  rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
  funext i
  simp
  ring

theorem eucl_double (a : Lattice) : euclNorm (2 • a) = 2 * euclNorm a := by
  rw [ObsTorus.euclNorm_eq_complex, ObsTorus.euclNorm_eq_complex]
  have he : (⟨(((2 : ℕ) • a) 0 : ℝ), (((2 : ℕ) • a) 1 : ℝ)⟩ : ℂ) =
      2 * (⟨a 0, a 1⟩ : ℂ) := by
    apply Complex.ext <;> simp
  rw [he, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]

theorem coarse_place_eq {G' : Type} [AddCommGroup G'] (T' : Periods G')
    {g : StepGrid} (hg : g.IsLawful) (hc : T.IsCoarse g T') (Y Z : G') :
    T.placeDist (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z)) =
      g.side * T'.dist Y Z := by
  have hp (v : Lattice) :
      g.blockPlace (T'.lift Y) - g.blockPlace (T'.lift Z) + 2 • (g.mat *ᵥ v) =
        2 • (g.mat *ᵥ (T'.lift Y - T'.lift Z + v)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub]
    funext i
    simp [StepGrid.blockPlace]
    ring
  have hside : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  apply le_antisymm
  · obtain ⟨w, hw, he⟩ := ObsTorus.exists_shortest T' Y Z
    let v := -w - T'.lift Y + T'.lift Z
    have hv : T'.proj v = 0 := by
      simp [v, hw, T'.proj_lift]
    have hh := place_le T (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z))
      ⟨g.mat *ᵥ v, (hc _).mpr ⟨v, hv, rfl⟩⟩
    change T.placeDist _ _ ≤ euclNorm (_ - _ + 2 • (g.mat *ᵥ v)) / 2 at hh
    rw [hp, eucl_double, ObsTorus.norm_mat hg] at hh
    have hv' : T'.lift Y - T'.lift Z + v = -w := by dsimp [v]; abel
    rw [hv', ObsTorus.euclNorm_neg, he] at hh
    linarith
  · obtain ⟨z, hz⟩ := place_shortest T (g.blockPlace (T'.lift Y))
      (g.blockPlace (T'.lift Z))
    have hz0 : T.proj z.val = 0 := z.property
    obtain ⟨v, hv, hv'⟩ := (hc _).mp hz0
    rw [hv', hp, eucl_double, ObsTorus.norm_mat hg] at hz
    have hd := ObsTorus.dist_le T' (x := Y) (y := Z)
      (z := -(T'.lift Y - T'.lift Z + v)) (by simp [T'.proj_lift, hv])
    rw [ObsTorus.euclNorm_neg] at hd
    have h := mul_le_mul_of_nonneg_left hd hside.le
    linarith

theorem edge_base_dist (e : EdgeOf Lattice) :
    placeDist (edgePlace e) (2 • e.1) = 1 / 2 := by
  unfold placeDist
  have he : edgePlace e - 2 • e.1 = unitStep e.2 := by
    funext i
    simp [edgePlace]
  rw [he, ObsEnergy.unit_length]

theorem coarse_base_dist (g : StepGrid) (hg : g.IsLawful) (f : EdgeOf Lattice) :
    placeDist (g.coarsePlace f) (g.blockPlace f.1) = g.side / 2 := by
  unfold placeDist
  have h : g.coarsePlace f - g.blockPlace f.1 = g.mat *ᵥ unitStep f.2 := by
    have he : edgePlace f = 2 • f.1 + unitStep f.2 := by
      funext i
      simp [edgePlace]
    unfold StepGrid.coarsePlace StepGrid.blockPlace
    rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
    funext i
    simp
  rw [h, ObsTorus.norm_mat hg, ObsEnergy.unit_length, mul_one]

theorem block_site_dist (g : StepGrid) (x Y : Lattice) :
    placeDist (2 • x) (g.blockPlace Y) = g.centreDist x Y := by
  unfold placeDist StepGrid.centreDist euclNorm StepGrid.centre StepGrid.blockPlace
  simp only [Pi.sub_apply, nsmul_eq_mul, Nat.cast_two, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  have h : (2 * (x 0 : ℝ) - ((g.twiceCentre 0 : ℝ) + 2 * (g.mat *ᵥ Y) 0)) ^ 2 +
      (2 * (x 1 : ℝ) - ((g.twiceCentre 1 : ℝ) + 2 * (g.mat *ᵥ Y) 1)) ^ 2 =
      4 * (((x 0 : ℝ) - ((g.twiceCentre 0 : ℝ) / 2 + (g.mat *ᵥ Y) 0)) ^ 2 +
        ((x 1 : ℝ) - ((g.twiceCentre 1 : ℝ) / 2 + (g.mat *ᵥ Y) 1)) ^ 2) := by ring
  rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

variable {G' : Type} [AddCommGroup G'] (T' : Periods G') {g : StepGrid}

theorem site_project_place (x : Lattice) (a : Lattice) :
    T.placeDist (T.sitePlace (T.proj x)) a = T.placeDist (2 • x) a := by
  let z : T.proj.ker := ⟨T.lift (T.proj x) - x, by simp [T.proj_lift]⟩
  have he : T.sitePlace (T.proj x) = 2 • x + 2 • z.val := by
    simp only [Periods.sitePlace, z, nsmul_sub]
    abel
  rw [he, place_shift]

theorem edge_project_place (e : EdgeOf Lattice) (a : Lattice) :
    T.placeDist (T.bondPlace (T.projEdge e)) a = T.placeDist (edgePlace e) a := by
  let z : T.proj.ker := ⟨T.lift (T.proj e.1) - e.1, by simp [T.proj_lift]⟩
  have he : (T.lift (T.proj e.1), e.2) = (e.1 + z.val, e.2) := by
    congr 1
    dsimp [z]
    abel
  change T.placeDist (edgePlace (T.lift (T.proj e.1), e.2)) a = _
  rw [he, edgePlace_add, place_shift]

theorem block_project_place (hc : T.IsCoarse g T') (Y : Lattice) (a : Lattice) :
    T.placeDist (g.blockPlace (T'.lift (T'.proj Y))) a = T.placeDist (g.blockPlace Y) a := by
  let z := T'.lift (T'.proj Y) - Y
  have hz : T'.proj z = 0 := by simp [z, T'.proj_lift]
  have hp : T.proj (g.mat *ᵥ z) = 0 := (hc _).mpr ⟨z, hz, rfl⟩
  have he : T'.lift (T'.proj Y) = Y + z := by dsimp [z]; abel
  rw [he, blockPlace_add]
  exact place_shift T _ _ ⟨_, hp⟩

theorem site_block_close (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : G) :
    T.placeDist (T.sitePlace x) (g.blockPlace (T'.lift (T.blockOf g T' x))) ≤ g.side := by
  rw [place_symm, Periods.blockOf, block_project_place T T' hc, place_symm]
  refine (place_plane_le T _ _).trans ?_
  rw [Periods.sitePlace, block_site_dist]
  exact (IndexSpread.proof g hg (T.lift x) 0).2.1

theorem site_in_blocks (hg : g.IsLawful) (hc : T.IsCoarse g T') (B : Finset G') (x : G)
    (hx : T.blockOf g T' x ∈ B) : x ∈ sitesOf g T T' B := by
  classical
  let z := T.lift x
  let Y := g.index z
  refine Finset.mem_biUnion.mpr ⟨T'.proj Y, hx, Finset.mem_image.mpr
    ⟨z - g.mat *ᵥ Y, ObsEnergy.offset_mem hg z, ?_⟩⟩
  unfold Periods.siteOf
  rw [map_add, map_sub]
  have he := ObsTorus.base_project hc Y
  simp only [Periods.siteOf, add_zero] at he
  rw [he]
  simp [z, T.proj_lift]

theorem near_site_block (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : G)
    (a : Lattice) :
    T.placeDist (g.blockPlace (T'.lift (T.blockOf g T' x))) a ≤
      g.side + T.placeDist (T.sitePlace x) a := by
  apply (place_triangle T _ (T.sitePlace x) a).trans
  rw [place_symm T _ (T.sitePlace x)]
  exact add_le_add (site_block_close T T' hg hc x) le_rfl

theorem near_bond_base (e : EdgeOf G) (a : Lattice) :
    T.placeDist (T.sitePlace e.1) a ≤ 1 / 2 + T.placeDist (T.bondPlace e) a := by
  refine (place_triangle T _ (T.bondPlace e) a).trans ?_
  rw [place_symm T (T.sitePlace e.1)]
  refine add_le_add ?_ le_rfl
  refine (place_plane_le T _ _).trans ?_
  exact (edge_base_dist (T.lift e.1, e.2)).le

theorem near_coarse_base (hg : g.IsLawful) (f : EdgeOf G') (a : Lattice) :
    T.placeDist (g.blockPlace (T'.lift f.1)) a ≤
      g.side / 2 + T.placeDist (g.coarsePlace (T'.lift f.1, f.2)) a := by
  refine (place_triangle T _ (g.coarsePlace (T'.lift f.1, f.2)) a).trans ?_
  rw [place_symm T (g.blockPlace (T'.lift f.1))]
  exact add_le_add ((place_plane_le T _ _).trans (coarse_base_dist g hg _).le) le_rfl

private theorem mem_planeBall_of_le (x z : Lattice) (r : ℝ)
    (hz : euclNorm (z - x) ≤ r) : z ∈ planeBall x r := by
  classical
  simp only [planeBall, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, hz⟩
  all_goals
    intro i
    have h := (ObsTorus.coord_abs_le (z - x) i).trans (hz.trans (Nat.le_ceil r))
    simp only [Pi.sub_apply, Int.cast_sub] at h
    rw [abs_le] at h
    first
    | exact_mod_cast (show (x i : ℝ) - ⌈r⌉₊ ≤ z i by linarith [h.1])
    | exact_mod_cast (show (z i : ℝ) ≤ x i + ⌈r⌉₊ by linarith [h.2])

theorem mem_wide_of_dist (M : ℕ) (t : ℝ) (P : Finset G') {Y Z : G'}
    (hY : Y ∈ P) (hZ : T'.dist Y Z ≤ t * M / g.side + 3) :
    Z ∈ wide g T' M t P := by
  classical
  obtain ⟨w, hw, he⟩ := ObsTorus.exists_shortest T' Y Z
  refine Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_image.mpr
    ⟨T'.lift Y + w, mem_planeBall_of_le _ _ _ ?_, ?_⟩⟩
  · rwa [add_sub_cancel_left, he]
  · rw [map_add, T'.proj_lift, hw]
    abel

/-- A block incident to the mark. -/
@[expose] def markAnchor (k : Mark G G') : G' :=
  Sum.elim (fun e => T.blockOf g T' e.1) (Sum.elim id Prod.fst) k

theorem mark_anchor_close (hg : g.IsLawful) (hc : T.IsCoarse g T')
    (k : Mark G G') :
    T.placeDist (g.blockPlace (T'.lift (markAnchor T T' (g := g) k)))
      (markPlace g T T' k) ≤ 2 * g.side := by
  have hs : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  rcases k with e | Y | f
  · have h := near_site_block T T' hg hc e.1 (T.bondPlace e)
    have hb := near_bond_base T e (T.bondPlace e)
    rw [place_self] at hb
    change T.placeDist (g.blockPlace (T'.lift (T.blockOf g T' e.1))) (T.bondPlace e) ≤ _
    linarith
  · change T.placeDist (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Y)) ≤ _
    rw [place_self]
    positivity
  · have h := near_coarse_base T T' hg f (g.coarsePlace (T'.lift f.1, f.2))
    rw [place_self] at h
    change T.placeDist (g.blockPlace (T'.lift f.1)) (g.coarsePlace (T'.lift f.1, f.2)) ≤ _
    linarith

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {X : StepOn 𝕜 n G G'} {s : StepState n G G'}

theorem placed_block (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (Y : G') (hY : X.Near s.m 40 (X.g.blockPlace (X.T'.lift Y))) :
    Y ∈ s.B := by
  classical
  obtain ⟨k, hk, hd⟩ := hY
  let Z := markAnchor X.T X.T' (g := X.g) k
  have hZ : Z ∈ X.place (StepOn.markLabel k) := by
    rcases k with e | z | f <;>
      simp [Z, markAnchor, StepOn.markLabel, StepOn.place]
  have hd' := mark_anchor_close X.T X.T' hg hc k
  have htri := place_triangle X.T (X.g.blockPlace (X.T'.lift Z))
    (markPlace X.g X.T X.T' k) (X.g.blockPlace (X.T'.lift Y))
  rw [place_symm X.T (markPlace X.g X.T X.T' k),
    coarse_place_eq X.T X.T' hg hc] at htri
  have hs : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hle : X.T'.dist Z Y ≤ 50 * X.M / X.g.side + 3 := by
    rw [show 50 * (X.M : ℝ) / X.g.side + 3 =
      (50 * (X.M : ℝ) + 3 * X.g.side) / X.g.side by field_simp, le_div_iff₀ hs]
    change X.T.placeDist _ _ ≤ _ at hd
    have hm : (0 : ℝ) ≤ X.M := Nat.cast_nonneg _
    linarith only [htri, hd', hd, hm, hs]
  apply hP k hk
  have hM : (StepOn.markLabel k).IsMark := by rcases k with e | z | f <;> trivial
  simpa only [StepOn.supp, ite_eq_left hM] using mem_wide_of_dist X.T' X.M 50 _ hZ hle

theorem near_bond_tip (e : EdgeOf G) (a : Lattice) :
    T.placeDist (T.sitePlace (T.tip e)) a ≤ 1 / 2 + T.placeDist (T.bondPlace e) a := by
  refine (place_triangle T _ (T.bondPlace e) a).trans (add_le_add ?_ le_rfl)
  have he : T.tip e = T.proj (T.lift e.1 + unitStep e.2) := by
    simp [Periods.tip, Periods.step, T.proj_lift]
  rw [he, site_project_place]
  refine (place_plane_le T _ _).trans ?_
  unfold placeDist Periods.bondPlace
  have hd : 2 • (T.lift e.1 + unitStep e.2) -
      edgePlace (T.lift e.1, e.2) = unitStep e.2 := by
    funext i
    simp [edgePlace]
    ring
  rw [hd, ObsEnergy.unit_length]

theorem near_coarse_tip (hg : g.IsLawful) (hc : T.IsCoarse g T') (f : EdgeOf G')
    (a : Lattice) :
    T.placeDist (g.blockPlace (T'.lift (T'.tip f))) a ≤
      g.side / 2 + T.placeDist (g.coarsePlace (T'.lift f.1, f.2)) a := by
  refine (place_triangle T _ (g.coarsePlace (T'.lift f.1, f.2)) a).trans
    (add_le_add ?_ le_rfl)
  have he : T'.tip f = T'.proj (T'.lift f.1 + unitStep f.2) := by
    simp [Periods.tip, Periods.step, T'.proj_lift]
  rw [he, block_project_place T T' hc]
  refine (place_plane_le T _ _).trans ?_
  have hh : g.blockPlace (T'.lift f.1 + unitStep f.2) -
      g.coarsePlace (T'.lift f.1, f.2) = g.mat *ᵥ unitStep f.2 := by
    rw [blockPlace_add]
    have he' : edgePlace (T'.lift f.1, f.2) =
        2 • T'.lift f.1 + unitStep f.2 := by
      funext i
      simp [edgePlace]
    unfold StepGrid.coarsePlace StepGrid.blockPlace
    rw [he', Matrix.mulVec_add, Matrix.mulVec_smul]
    funext i
    simp
    ring
  rw [placeDist, hh, ObsTorus.norm_mat hg, ObsEnergy.unit_length, mul_one]

theorem placed_fine (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    (e : EdgeOf G) (he : X.Near s.m 30 (X.T.bondPlace e)) : e ∈ X.edges s.B := by
  classical
  obtain ⟨k, hk, hd⟩ := he
  have hmem (x : G)
      (hx : X.T.placeDist (X.T.sitePlace x) (markPlace X.g X.T X.T' k) ≤
        1 / 2 + X.T.placeDist (X.T.bondPlace e) (markPlace X.g X.T X.T' k)) :
      x ∈ X.sites s.B := by
    apply site_in_blocks X.T X.T' hg hc
    apply placed_block hg hc hP
    refine ⟨k, hk, ?_⟩
    have h := near_site_block X.T X.T' hg hc x (markPlace X.g X.T X.T' k)
    change _ ≤ (40 : ℝ) * X.M
    change _ ≤ (30 : ℝ) * X.M at hd
    linarith
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true]
  exact ⟨hmem _ (near_bond_base X.T e _), hmem _ (near_bond_tip X.T e _)⟩

theorem placed_coarse (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hM : (X.g.side : ℝ) ≤ X.M)
    (f : EdgeOf G') (hf : X.Near s.m 30 (X.g.coarsePlace (X.T'.lift f.1, f.2))) :
    f ∈ X.T'.bondsIn s.B := by
  classical
  obtain ⟨k, hk, hd⟩ := hf
  have hmem (Y : G')
      (hY : X.T.placeDist (X.g.blockPlace (X.T'.lift Y)) (markPlace X.g X.T X.T' k) ≤
        X.g.side / 2 + X.T.placeDist (X.g.coarsePlace (X.T'.lift f.1, f.2))
          (markPlace X.g X.T X.T' k)) :
      Y ∈ s.B := by
    apply placed_block hg hc hP
    refine ⟨k, hk, ?_⟩
    change _ ≤ (30 : ℝ) * X.M at hd
    linarith
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  exact ⟨hmem _ (near_coarse_base X.T X.T' hg f _),
    hmem _ (near_coarse_tip X.T X.T' hg hc f _)⟩

theorem near_mono {t t' : ℝ} (h : t ≤ t') (a : Lattice)
    (ha : X.Near s.m t a) : X.Near s.m t' a := by
  obtain ⟨k, hk, hd⟩ := ha
  exact ⟨k, hk, hd.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))⟩

theorem near_transfer {t t' : ℝ} {a b : Lattice} (ha : X.Near s.m t a)
    (h : X.T.placeDist b a ≤ (t' - t) * X.M) : X.Near s.m t' b := by
  obtain ⟨k, hk, hd⟩ := ha
  refine ⟨k, hk, (place_triangle X.T b a _).trans ?_⟩
  change _ ≤ t * X.M at hd
  change _ ≤ t' * X.M
  linarith only [hd, h]

end SigmaModel.EnergyLowerAt

