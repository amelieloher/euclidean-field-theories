module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.TorusStep.ParentSpread
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Fold.BlockSupport
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-!
# Locality of selected-row normal components (L1361–L1374)

The row kernels are cut in midpoint coordinates. We compare them in doubled coordinates
before estimating the parent-spin chords along unmarked paths.
-/

public section

namespace SigmaModel.SquareNormal

open scoped Matrix
open ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {g : StepGrid} {T : Periods G} {T' : Periods G'}

private theorem norm_double (z : Lattice) : euclNorm (2 • z) = 2 * euclNorm z := by
  rw [ObsTorus.euclNorm_eq_complex, ObsTorus.euclNorm_eq_complex]
  have h : (⟨((2 • z : Lattice) 0 : ℝ), ((2 • z : Lattice) 1 : ℝ)⟩ : ℂ) =
      (2 : ℝ) • (⟨(z 0 : ℝ), (z 1 : ℝ)⟩ : ℂ) := by
    apply Complex.ext <;> simp
  rw [h, norm_smul]
  norm_num

private theorem norm_sub_le (a b : Lattice) : euclNorm (a - b) ≤ euclNorm a + euclNorm b := by
  rw [sub_eq_add_neg, ← ObsTorus.euclNorm_neg b]
  exact ObsTorus.euclNorm_add_le _ _

/-- Two doubled places have lifts within r fine units. -/
@[expose] def PlaceLe (T : Periods G) (a b : Lattice) (r : ℝ) : Prop :=
  ∃ p : Lattice, T.proj p = 0 ∧ euclNorm (a - b + 2 • p) / 2 ≤ r

theorem PlaceLe.symm {a b : Lattice} {r : ℝ} (h : PlaceLe T a b r) : PlaceLe T b a r := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨-p, by rw [map_neg, hp, neg_zero], ?_⟩
  rw [show b - a + 2 • (-p) = -(a - b + 2 • p) by abel, ObsTorus.euclNorm_neg]
  exact h

theorem PlaceLe.trans {a b c : Lattice} {r s : ℝ} (h : PlaceLe T a b r)
    (k : PlaceLe T b c s) : PlaceLe T a c (r + s) := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨q, hq, k⟩ := k
  refine ⟨p + q, by simp [hp, hq], ?_⟩
  rw [show a - c + 2 • (p + q) = (a - b + 2 • p) + (b - c + 2 • q) by abel]
  linarith [ObsTorus.euclNorm_add_le (a - b + 2 • p) (b - c + 2 • q)]

theorem PlaceLe.mono {a b : Lattice} {r s : ℝ} (h : PlaceLe T a b r) (hrs : r ≤ s) :
    PlaceLe T a b s := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, h.trans hrs⟩

theorem PlaceLe.shift {a b p q : Lattice} {r : ℝ} (h : PlaceLe T a b r)
    (hp : T.proj p = 0) (hq : T.proj q = 0) :
    PlaceLe T (a + 2 • p) (b + 2 • q) r := by
  obtain ⟨z, hz, h⟩ := h
  refine ⟨z - p + q, by simp [hz, hp, hq], ?_⟩
  convert h using 2; abel_nf

theorem PlaceLe.of_plane {a b : Lattice} {r : ℝ} (h : placeDist a b ≤ r) :
    PlaceLe T a b r :=
  ⟨0, map_zero _, by simpa [placeDist] using h⟩

theorem PlaceLe.dist_le {a b : Lattice} {r : ℝ} (h : PlaceLe T a b r) :
    T.placeDist a b ≤ r := by
  obtain ⟨p, hp, h⟩ := h
  exact (ciInf_le (f := fun z : {z : Lattice // T.proj z = 0} =>
      euclNorm (a - b + 2 • (z : Lattice)) / 2)
    ⟨0, by
      rintro _ ⟨z, rfl⟩
      exact div_nonneg (ObsTorus.euclNorm_nonneg _) (by norm_num)⟩ ⟨p, hp⟩).trans h

theorem place_sites {x y : G} {r : ℝ} (h : T.dist x y ≤ r) :
    PlaceLe T (T.sitePlace x) (T.sitePlace y) r := by
  obtain ⟨z, hz, hnorm⟩ := ObsTorus.exists_shortest T x y
  let p := T.lift y - T.lift x - z
  refine ⟨p, by simp [p, hz, T.proj_lift], ?_⟩
  rw [show T.sitePlace x - T.sitePlace y + 2 • p = 2 • (-z) by
    unfold Periods.sitePlace p; abel, norm_double, ObsTorus.euclNorm_neg, hnorm]
  linarith

theorem place_to_sites {x y : G} {r : ℝ}
    (h : PlaceLe T (T.sitePlace x) (T.sitePlace y) r) : T.dist x y ≤ r := by
  obtain ⟨p, hp, h⟩ := h
  rw [show T.sitePlace x - T.sitePlace y + 2 • p =
      2 • (T.lift x - T.lift y + p) by unfold Periods.sitePlace; abel, norm_double] at h
  have hd := ObsTorus.dist_le T (z := T.lift y - T.lift x - p) (x := x) (y := y)
    (by simp [hp, T.proj_lift])
  rw [show T.lift y - T.lift x - p = -(T.lift x - T.lift y + p) by abel,
    ObsTorus.euclNorm_neg] at hd
  linarith

private theorem edge_place_shift (e : EdgeOf Lattice) (p : Lattice) :
    edgePlace (e.1 + p, e.2) = edgePlace e + 2 • p := by
  ext i
  simp [edgePlace]
  ring

private theorem coarse_place_shift (e : EdgeOf Lattice) (p : Lattice) :
    g.coarsePlace (e.1 + p, e.2) = g.coarsePlace e + 2 • (g.mat *ᵥ p) := by
  unfold StepGrid.coarsePlace
  rw [edge_place_shift, Matrix.mulVec_add, Matrix.mulVec_smul]
  ext i
  simp
  ring

theorem place_fine_lift (e : EdgeOf Lattice) {a : Lattice} {r : ℝ}
    (h : PlaceLe T a (edgePlace e) r) :
    PlaceLe T a (T.bondPlace (T.proj e.1, e.2)) r := by
  let p := T.lift (T.proj e.1) - e.1
  have hp : T.proj p = 0 := by simp [p, T.proj_lift]
  have he : T.bondPlace (T.proj e.1, e.2) = edgePlace e + 2 • p := by
    unfold Periods.bondPlace
    rw [← edge_place_shift]
    congr 2
    dsimp [p]
    abel
  rw [he]
  simpa using h.shift (p := 0) (map_zero _) hp

theorem place_coarse_lift (hc : T.IsCoarse g T') (e : EdgeOf Lattice)
    {a : Lattice} {r : ℝ} (h : PlaceLe T a (g.coarsePlace e) r) :
    PlaceLe T a (g.coarsePlace (T'.lift (T'.proj e.1), e.2)) r := by
  let p := T'.lift (T'.proj e.1) - e.1
  have hp : T'.proj p = 0 := by simp [p, T'.proj_lift]
  have hp' : T.proj (g.mat *ᵥ p) = 0 := (hc _).mpr ⟨p, hp, rfl⟩
  rw [show T'.lift (T'.proj e.1) = e.1 + p by dsimp [p]; abel, coarse_place_shift]
  simpa using h.shift (p := 0) (map_zero _) hp'

private theorem place_site_lift (z : Lattice) {a : Lattice} {r : ℝ}
    (h : PlaceLe T a (2 • z) r) : PlaceLe T a (T.sitePlace (T.proj z)) r := by
  let p := T.lift (T.proj z) - z
  have hp : T.proj p = 0 := by simp [p, T.proj_lift]
  have he : T.sitePlace (T.proj z) = 2 • z + 2 • p := by
    unfold Periods.sitePlace p
    abel
  rw [he]
  simpa using h.shift (p := 0) (map_zero _) hp

theorem fine_base_place (e : EdgeOf G) :
    PlaceLe T (T.bondPlace e) (T.sitePlace e.1) (1 / 2) := by
  apply PlaceLe.of_plane
  unfold placeDist
  rw [show T.bondPlace e - T.sitePlace e.1 = unitStep e.2 by
    ext i; simp [Periods.bondPlace, Periods.sitePlace, edgePlace], unit_length]

theorem fine_tip_place (e : EdgeOf G) :
    PlaceLe T (T.bondPlace e) (T.sitePlace (T.tip e)) (1 / 2) := by
  have h : PlaceLe T (T.bondPlace e) (2 • (T.lift e.1 + unitStep e.2)) (1 / 2) := by
    apply PlaceLe.of_plane
    unfold placeDist
    rw [show T.bondPlace e - 2 • (T.lift e.1 + unitStep e.2) = -unitStep e.2 by
      ext i; simp [Periods.bondPlace, edgePlace]; ring, ObsTorus.euclNorm_neg, unit_length]
  simpa [Periods.tip, Periods.step, T.proj_lift] using place_site_lift _ h

private theorem centre_offset_bound (hg : g.IsLawful) :
    euclNorm g.twiceCentre / 2 ≤ g.side := by
  have hc := (IndexSpread.proof g hg 0 0).2.1
  rw [hg.origin] at hc
  have he : euclNorm g.twiceCentre / 2 = g.centreDist 0 0 := by
    unfold euclNorm StepGrid.centreDist StepGrid.centre
    simp only [Pi.zero_apply, Matrix.mulVec_zero, Int.cast_zero, add_zero, zero_sub]
    rw [show (-((g.twiceCentre 0 : ℝ) / 2)) ^ 2 +
      (-((g.twiceCentre 1 : ℝ) / 2)) ^ 2 =
        ((g.twiceCentre 0 : ℝ) ^ 2 + (g.twiceCentre 1 : ℝ) ^ 2) / 4 by ring,
      Real.sqrt_div (by positivity)]
    rw [show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  exact he.trans_le hc

theorem block_base_place (hg : g.IsLawful) (Y : G') :
    PlaceLe T (g.blockPlace (T'.lift Y)) (T.sitePlace (T.blockBase g T' Y)) g.side := by
  have h : PlaceLe T (g.blockPlace (T'.lift Y)) (2 • (g.mat *ᵥ T'.lift Y)) g.side := by
    apply PlaceLe.of_plane
    unfold placeDist
    rw [show g.blockPlace (T'.lift Y) - 2 • (g.mat *ᵥ T'.lift Y) = g.twiceCentre by
      ext i; simp [StepGrid.blockPlace]]
    exact centre_offset_bound hg
  simpa [Periods.blockBase, Periods.siteOf] using place_site_lift _ h

theorem coarse_base_place (hg : g.IsLawful) (e : EdgeOf G') :
    PlaceLe T (g.coarsePlace (T'.lift e.1, e.2))
      (T.sitePlace (T.blockBase g T' e.1)) (2 * g.side) := by
  have h : PlaceLe T (g.coarsePlace (T'.lift e.1, e.2)) (g.blockPlace (T'.lift e.1))
      (g.side / 2) := by
    apply PlaceLe.of_plane
    unfold placeDist
    rw [show g.coarsePlace (T'.lift e.1, e.2) - g.blockPlace (T'.lift e.1) =
        g.mat *ᵥ unitStep e.2 by
      have he : edgePlace (T'.lift e.1, e.2) = 2 • T'.lift e.1 + unitStep e.2 := by
        ext i; simp [edgePlace]
      unfold StepGrid.coarsePlace StepGrid.blockPlace
      rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
      ext i; simp, ObsTorus.norm_mat hg, unit_length, mul_one]
  exact (h.trans (block_base_place hg _)).mono (by linarith [Nat.cast_nonneg (α := ℝ) g.side])

theorem blockOf_base (hg : g.IsLawful) (hc : T.IsCoarse g T') (Y : G') :
    T.blockOf g T' (T.blockBase g T' Y) = Y :=
  LiftFlatScore.blockOf_siteOf hg T T' hc _ ((ObsFold.mem_block hg _).mpr hg.origin)

theorem parent_base_dist (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : G) :
    T.dist (T.blockBase g T' (T.blockOf g T' x)) x ≤ 2 * g.side := by
  obtain ⟨⟨Y, k⟩, rfl⟩ := (blockSiteEquiv hg hc).surjective x
  rw [blockSiteEquiv_apply, LiftFlatScore.blockOf_siteOf hg T T' hc Y k.property]
  refine (ObsTorus.dist_le T (z := k.val) ?_).trans
    (block_diameter hg ((ObsFold.mem_block hg _).mp k.property))
  simp [Periods.blockBase, Periods.siteOf, map_add]

theorem coarse_dist_le (hg : g.IsLawful) (hc : T.IsCoarse g T') (Y Z : G') :
    (g.side : ℝ) * T'.dist Y Z ≤ T.dist (T.blockBase g T' Y) (T.blockBase g T' Z) := by
  obtain ⟨z, hz, hnorm⟩ := ObsTorus.exists_shortest T
    (T.blockBase g T' Y) (T.blockBase g T' Z)
  have hp : T.proj (z - g.mat *ᵥ (T'.lift Z - T'.lift Y)) = 0 := by
    rw [Matrix.mulVec_sub, map_sub, map_sub, hz]
    simp [Periods.blockBase, Periods.siteOf]
  obtain ⟨p, hp, he⟩ := (hc _).mp hp
  have he' : z = g.mat *ᵥ (T'.lift Z - T'.lift Y + p) := by
    rw [Matrix.mulVec_add, ← he]; abel
  have h := ObsTorus.dist_le T' (x := Y) (y := Z) (z := T'.lift Z - T'.lift Y + p)
    (by simp [hp, T'.proj_lift])
  rw [← hnorm, he', ObsTorus.norm_mat hg]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

private theorem base_step_dist (hg : g.IsLawful) (hc : T.IsCoarse g T') (f : EdgeOf G') :
    T.dist (T.blockBase g T' f.1) (T.blockBase g T' (T'.tip f)) ≤ g.side := by
  rw [show (g.side : ℝ) = euclNorm (g.mat *ᵥ unitStep f.2) by
    rw [ObsTorus.norm_mat hg, unit_length, mul_one]]
  apply ObsTorus.dist_le T
  have h := ObsTorus.base_project (g := g) hc (T'.lift f.1 + unitStep f.2)
  rw [map_add, T'.proj_lift, ← Periods.step, ← Periods.tip] at h
  change T.proj (g.mat *ᵥ unitStep f.2) =
    T.siteOf g T' (T'.tip f) 0 - T.siteOf g T' f.1 0
  rw [h, Matrix.mulVec_add, map_add]
  simp [Periods.siteOf]

theorem mem_wide_base (hg : g.IsLawful) (hc : T.IsCoarse g T') {M : ℕ} {Y o : G'}
    (h : T.dist (T.blockBase g T' o) (T.blockBase g T' Y) ≤ M) :
    Y ∈ wide g T' M 1 {o} := by
  classical
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  obtain ⟨z, hz, hn⟩ := ObsTorus.exists_shortest T' o Y
  have hb : euclNorm z ≤ (M : ℝ) / g.side := by
    rw [hn, le_div_iff₀ hside, mul_comm]
    exact (coarse_dist_le hg hc o Y).trans h
  refine Finset.mem_biUnion.mpr ⟨o, Finset.mem_singleton_self _, Finset.mem_image.mpr
    ⟨T'.lift o + z, ?_, by rw [map_add, T'.proj_lift, hz]; abel⟩⟩
  apply Finset.mem_filter.mpr
  constructor
  · rw [Finset.mem_Icc]
    constructor <;> intro i
    all_goals
      have hz' := (ObsTorus.coord_abs_le z i).trans
        (hb.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3)))
      have hz'' := hz'.trans (Nat.le_ceil _)
      rw [abs_le] at hz''
      simp only [one_mul, Pi.add_apply]
      first
      | exact_mod_cast (show (T'.lift o i : ℝ) - (⌈(M : ℝ) / g.side + 3⌉₊ : ℕ) ≤
            (T'.lift o i : ℝ) + z i by linarith [hz''.1])
      | exact_mod_cast (show (T'.lift o i : ℝ) + z i ≤
            (T'.lift o i : ℝ) + (⌈(M : ℝ) / g.side + 3⌉₊ : ℕ) by linarith [hz''.2])
  · simpa [one_mul] using hb.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3))

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The place of a row of the physical vector. -/
@[expose] def rowP (h : RowOf G ⊕ G') : Lattice :=
  rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)

/-- The place of a coarse bond. -/
@[expose] def coarseP (f : EdgeOf G') : Lattice := X.g.coarsePlace (X.T'.lift f.1, f.2)

theorem row_place_near (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {h : RowOf G ⊕ G'} {o : G'} (ho : X.IsRowAt h o) :
    PlaceLe X.T (X.T.sitePlace (X.T.blockBase X.g X.T' o)) (rowP X h)
      (3 * X.g.side + 1) := by
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  cases h with
  | inl ρ =>
    change X.T.blockOf X.g X.T' ρ.2.1 = o ∨
      X.T.blockOf X.g X.T' (X.T.tip ρ.2) = o at ho
    rcases ho with ho | ho
    · have h₁ := parent_base_dist hg hc ρ.2.1
      rw [ho] at h₁
      exact ((place_sites h₁).trans (fine_base_place ρ.2).symm).mono (by linarith)
    · have h₁ := parent_base_dist hg hc (X.T.tip ρ.2)
      rw [ho] at h₁
      exact ((place_sites h₁).trans (fine_tip_place ρ.2).symm).mono (by linarith)
  | inr Y =>
    change Y = o at ho
    subst Y
    exact (block_base_place hg o).symm.mono (by linarith)

theorem fine_root_place {e f : EdgeOf G} (h : X.ker.root e f ≠ 0) :
    PlaceLe X.T (X.T.bondPlace e) (X.T.bondPlace f) (cutRange X.M) := by
  classical
  change foldKernel (fun e : EdgeOf G => (X.T.lift e.1, e.2))
    (fun e : EdgeOf Lattice => (X.T.proj e.1, e.2)) X.cutO.root e f ≠ 0 at h
  obtain ⟨⟨z, i⟩, hz, hn⟩ := foldKernel_ne_zero h
  change (X.T.proj z, i) = f at hz
  have hd : placeDist (X.T.bondPlace e) (edgePlace (z, i)) ≤ cutRange X.M := by
    by_contra hh
    change (if placeDist (X.T.bondPlace e) (edgePlace (z, i)) ≤ cutRange X.M
      then X.O.root (X.T.lift e.1, e.2) (z, i) else 0) ≠ 0 at hn
    rw [ite_eq_right hh] at hn
    exact hn rfl
  rw [← hz]
  exact place_fine_lift (T := X.T) (z, i) (PlaceLe.of_plane (T := X.T) hd)

theorem coarse_root_place (hc : X.T.IsCoarse X.g X.T') {e f : EdgeOf G'}
    (h : X.ker.root' e f ≠ 0) :
    PlaceLe X.T (coarseP X e) (coarseP X f) (cutRange X.M) := by
  classical
  change foldKernel (fun e : EdgeOf G' => (X.T'.lift e.1, e.2))
    (fun e : EdgeOf Lattice => (X.T'.proj e.1, e.2)) X.cutO.root' e f ≠ 0 at h
  obtain ⟨⟨z, i⟩, hz, hn⟩ := foldKernel_ne_zero h
  change (X.T'.proj z, i) = f at hz
  have hd : placeDist (coarseP X e) (X.g.coarsePlace (z, i)) ≤ cutRange X.M := by
    by_contra hh
    change (if placeDist (coarseP X e) (X.g.coarsePlace (z, i)) ≤ cutRange X.M
      then X.O.root' (X.T'.lift e.1, e.2) (z, i) else 0) ≠ 0 at hn
    rw [ite_eq_right hh] at hn
    exact hn rfl
  rw [← hz]
  exact place_coarse_lift (T := X.T) (g := X.g) (T' := X.T') hc (z, i)
    (PlaceLe.of_plane (T := X.T) hd)

theorem isoM_place (hc : X.T.IsCoarse X.g X.T') {h : RowOf G ⊕ G'}
    {f : RowOf G'} (hn : X.ker.isoM h f ≠ 0) :
    PlaceLe X.T (rowP X h) (coarseP X f.2) (cutRange X.M) := by
  classical
  change foldKernel
    (Sum.map (Prod.map id (fun e : EdgeOf G => (X.T.lift e.1, e.2))) X.T'.lift)
    (Prod.map id (fun e : EdgeOf Lattice => (X.T'.proj e.1, e.2))) X.cutO.isoM h f ≠ 0 at hn
  obtain ⟨⟨i, z, j⟩, hz, hne⟩ := foldKernel_ne_zero hn
  change (i, X.T'.proj z, j) = f at hz
  have hd : placeDist (rowP X h) (X.g.coarsePlace (z, j)) ≤ cutRange X.M := by
    by_contra hh
    cases h with
    | inl ρ =>
      change (if placeDist (rowP X (Sum.inl ρ)) (X.g.coarsePlace (z, j)) ≤ cutRange X.M
        then X.O.isoM (Sum.inl (ρ.1, X.T.lift ρ.2.1, ρ.2.2)) (i, z, j)
        else 0) ≠ 0 at hne
      exact hne (ite_eq_right hh)
    | inr Y =>
      change (if placeDist (rowP X (Sum.inr Y)) (X.g.coarsePlace (z, j)) ≤ cutRange X.M
        then X.O.isoM (Sum.inr (X.T'.lift Y)) (i, z, j) else 0) ≠ 0 at hne
      exact hne (ite_eq_right hh)
  rw [← hz]
  exact place_coarse_lift (T := X.T) (g := X.g) (T' := X.T') hc (z, j)
    (PlaceLe.of_plane (T := X.T) hd)

theorem rowK_place (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) {h : RowOf G ⊕ G'} {x : G} (hn : X.rowK h x ≠ 0) :
    PlaceLe X.T (rowP X h) (X.T.sitePlace x) (cutRange X.M + 3 * X.g.side + 1) := by
  classical
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  have hcut : (0 : ℝ) ≤ cutRange X.M := Nat.cast_nonneg _
  cases h with
  | inl ρ =>
    change rowKer X.T.step X.S.c₀ X.ker.root ρ x ≠ 0 at hn
    have hgrad {e : EdgeOf G} (he : gradKer X.T.step e x ≠ 0) :
        PlaceLe X.T (X.T.bondPlace e) (X.T.sitePlace x) (1 / 2) := by
      rcases gradKer_ne_zero he with rfl | rfl
      · exact fine_base_place e
      · exact fine_tip_place e
    unfold rowKer at hn
    split_ifs at hn
    · exact (hgrad (right_ne_zero_of_mul hn)).mono (by linarith)
    · obtain ⟨f, hf⟩ : ∃ f, X.ker.root ρ.2 f * gradKer X.T.step f x ≠ 0 := by
        by_contra! hh
        exact hn ((tsum_congr hh).trans tsum_zero)
      exact ((fine_root_place X (left_ne_zero_of_mul hf)).trans
        (hgrad (right_ne_zero_of_mul hf))).mono (by linarith)
  | inr Y =>
    have hf : foldKernel X.T'.lift X.T.proj X.g.avg Y x ≠ 0 := by
      intro hf
      apply hn
      change -foldKernel X.T'.lift X.T.proj X.O.avg Y x = 0
      rw [ha, hf, neg_zero]
    exact ((block_base_place hg Y).trans (place_sites (avg_range hg hc Y x hf))).mono
      (by linarith)

theorem cut_small (M : ℕ) : (cutRange M : ℝ) ≤ (M : ℝ) / 1000000 := by
  have h : cutRange M * 1000000 ≤ M := by
    unfold cutRange
    omega
  have hr : (cutRange M : ℝ) * 1000000 ≤ (M : ℝ) := by exact_mod_cast h
  linarith

theorem selected_output_chord (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {s : StepState n G G'} {o : G'} {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m)
    (ho : X.IsRowAt h o) (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hM : 1000 * (X.g.side : ℝ) + 1000 ≤ X.M)
    {f : EdgeOf G'} (hf : X.T.dist (X.T.blockBase X.g X.T' o)
      (X.T.blockBase X.g X.T' f.1) ≤ X.M / 10) :
    ‖X.T'.diff s.V f‖ ≤ 4 * X.u' := by
  classical
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  have ht := (dist_triangle X.T (X.T.blockBase X.g X.T' o)
    (X.T.blockBase X.g X.T' f.1) (X.T.blockBase X.g X.T' (X.T'.tip f))).trans
      (add_le_add hf (base_step_dist hg hc f))
  have hm : f ∈ X.T'.bondsIn (wide X.g X.T' X.M 1 {o}) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · exact mem_wide_base hg hc (hf.trans (by linarith))
    · exact mem_wide_base hg hc (ht.trans (by linarith))
  apply (hgood f hm ?_).le
  intro hmark
  have hn := (Finset.mem_filter.mp hh).2
  apply hn
  refine ⟨Sum.inr (Sum.inr f), hmark, ?_⟩
  change X.T.placeDist (rowP X h) (coarseP X f) ≤ _
  have hp := ((row_place_near X hg hc ho).symm.trans (place_sites hf)).trans
    (coarse_base_place hg f).symm
  exact hp.dist_le.trans (by linarith)

theorem parent_local_chord (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {s : StepState n G G'} {o : G'} {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m)
    (ho : X.IsRowAt h o) (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hM : 1000 * (X.g.side : ℝ) + 1000 ≤ X.M)
    {x : G} (hx : X.T.dist (X.T.blockBase X.g X.T' o) x ≤ X.M / 100) :
    ‖(X.parent s.V x : Amb n) - s.V o‖ ≤ 16 * (1 + (X.M : ℝ) / 100 / X.g.side) * X.u' := by
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  have h := ParentSpread.proof X.g G G' X.T X.T' n s.V
    (X.T.blockBase X.g X.T' o) x (X.M / 100) (4 * X.u') hg hc hx
    (fun f hf => selected_output_chord X hg hc hh ho hgood hM
      (hf.trans (by linarith)))
  rw [blockOf_base hg hc, norm_sub_rev] at h
  change ‖(X.parent s.V x : Amb n) - s.V o‖ ≤ _
  have he : 4 * (1 + (X.M : ℝ) / 100 / X.g.side) * (4 * X.u') =
      16 * (1 + (X.M : ℝ) / 100 / X.g.side) * X.u' := by ring
  rw [he] at h
  exact h

theorem parent_mem_wide (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {o : G'} (hM : 1000 * (X.g.side : ℝ) + 1000 ≤ X.M)
    {x : G} (hx : X.T.dist (X.T.blockBase X.g X.T' o) x ≤ X.M / 100) :
    X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o} := by
  apply mem_wide_base hg hc
  have hp := parent_base_dist hg hc x
  rw [dist_symm] at hp
  have h := (dist_triangle X.T (X.T.blockBase X.g X.T' o) x
    (X.T.blockBase X.g X.T' (X.T.blockOf X.g X.T' x))).trans (add_le_add hx hp)
  exact h.trans (by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])

theorem site_near_row (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {o : G'} {h : RowOf G ⊕ G'} (ho : X.IsRowAt h o)
    (hM : 1000 * (X.g.side : ℝ) + 1000 ≤ X.M)
    {x : G} (hx : PlaceLe X.T (rowP X h) (X.T.sitePlace x)
      (cutRange X.M + 3 * X.g.side + 1)) :
    X.T.dist (X.T.blockBase X.g X.T' o) x ≤ X.M / 100 := by
  have hp := (row_place_near X hg hc ho).trans hx
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  exact (place_to_sites hp).trans (by linarith [cut_small X.M])

theorem fine_edge_near_row (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {o : G'} {h : RowOf G ⊕ G'} (ho : X.IsRowAt h o)
    (hM : 1000 * (X.g.side : ℝ) + 1000 ≤ X.M)
    {f : EdgeOf G} (hf : PlaceLe X.T (rowP X h) (X.T.bondPlace f) (cutRange X.M)) :
    X.T.dist (X.T.blockBase X.g X.T' o) f.1 ≤ X.M / 100 ∧
      X.T.dist (X.T.blockBase X.g X.T' o) (X.T.tip f) ≤ X.M / 100 := by
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  exact ⟨site_near_row X hg hc ho hM ((hf.trans (fine_base_place f)).mono (by linarith)),
    site_near_row X hg hc ho hM ((hf.trans (fine_tip_place f)).mono (by linarith))⟩

theorem coarse_edge_near_row (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {o : G'} {h : RowOf G ⊕ G'} (ho : X.IsRowAt h o)
    (hM : 1000 * (X.g.side : ℝ) + 1000 ≤ X.M)
    {f : EdgeOf G'} (hf : PlaceLe X.T (rowP X h) (coarseP X f) (2 * cutRange X.M)) :
    X.T.dist (X.T.blockBase X.g X.T' o) (X.T.blockBase X.g X.T' f.1) ≤ X.M / 100 ∧
    X.T.dist (X.T.blockBase X.g X.T' o) (X.T.blockBase X.g X.T' (X.T'.tip f)) ≤ X.M / 100 := by
  have hp := ((row_place_near X hg hc ho).trans hf).trans (coarse_base_place hg f)
  have hb := place_to_sites hp
  have ht := (dist_triangle X.T (X.T.blockBase X.g X.T' o)
    (X.T.blockBase X.g X.T' f.1) (X.T.blockBase X.g X.T' (X.T'.tip f))).trans
    (add_le_add hb (base_step_dist hg hc f))
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  exact ⟨hb.trans (by linarith [cut_small X.M]), ht.trans (by linarith [cut_small X.M])⟩

theorem block_site_near (hg : X.g.IsLawful) {o : G'}
    (hM : 1000 * (X.g.side : ℝ) + 1000 ≤ X.M) {k : Lattice} (hk : k ∈ X.g.block) :
    X.T.dist (X.T.blockBase X.g X.T' o) (X.T.siteOf X.g X.T' o k) ≤ X.M / 100 := by
  have h := (ObsTorus.dist_le X.T (z := k)
    (x := X.T.blockBase X.g X.T' o) (y := X.T.siteOf X.g X.T' o k)
    (by simp [Periods.blockBase, Periods.siteOf])).trans
      (block_diameter hg ((ObsFold.mem_block hg _).mp hk))
  exact h.trans (by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])

end SigmaModel.SquareNormal

