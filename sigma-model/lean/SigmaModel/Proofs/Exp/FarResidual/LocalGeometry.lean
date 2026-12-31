module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Obs.Grid.Geometry
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-!
# Local distances for FarResidual (L1345–L1350, L1378)

The buffer from the marks permits comparisons on a finite neighbourhood of the row.
-/

public section

namespace SigmaModel.FarResidual

open ObsTorus
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem place_le (T : Periods G) (a b p : Lattice) (hp : T.proj p = 0) :
    T.placeDist a b ≤ euclNorm (a - b + 2 • p) / 2 := by
  unfold Periods.placeDist
  refine ciInf_le (f := fun z : {z : Lattice // T.proj z = 0} =>
    euclNorm (a - b + 2 • z.val) / 2) ?_ ⟨p, hp⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact div_nonneg (euclNorm_nonneg _) (by norm_num)

theorem place_attained (T : Periods G) (a b : Lattice) :
    ∃ p, T.proj p = 0 ∧ T.placeDist a b = euclNorm (a - b + 2 • p) / 2 := by
  classical
  let f (p : Lattice) := ((a - b + 2 • p) 0).natAbs ^ 2 +
    ((a - b + 2 • p) 1).natAbs ^ 2
  have h : ∃ m, ∃ p, T.proj p = 0 ∧ f p = m := ⟨f 0, 0, map_zero _, rfl⟩
  obtain ⟨p, hp, hmin⟩ := Nat.find_spec h
  have hn (z : Lattice) : euclNorm (a - b + 2 • z) = √(f z : ℝ) := by
    simp [f, euclNorm, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  refine ⟨p, hp, le_antisymm (place_le T a b p hp) ?_⟩
  unfold Periods.placeDist
  have : Nonempty {p : Lattice // T.proj p = 0} := ⟨⟨0, map_zero _⟩⟩
  apply le_ciInf
  intro q
  rw [hn, hn]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by
    have hq := Nat.find_min' h ⟨q, q.property, rfl⟩
    rw [← hmin] at hq
    exact_mod_cast hq)) (by norm_num)

theorem place_triangle (T : Periods G) (a b c : Lattice) :
    T.placeDist a c ≤ T.placeDist a b + T.placeDist b c := by
  obtain ⟨p, hp, he⟩ := place_attained T a b
  obtain ⟨q, hq, hf⟩ := place_attained T b c
  rw [he, hf]
  apply (place_le T a c (p + q) (by simp [hp, hq])).trans
  rw [show a - c + 2 • (p + q) = (a - b + 2 • p) + (b - c + 2 • q) by
    rw [nsmul_add]; abel]
  linarith [euclNorm_add_le (a - b + 2 • p) (b - c + 2 • q)]

theorem place_symm (T : Periods G) (a b : Lattice) :
    T.placeDist a b = T.placeDist b a := by
  suffices h : ∀ a b, T.placeDist a b ≤ T.placeDist b a from le_antisymm (h a b) (h b a)
  intro a b
  obtain ⟨p, hp, he⟩ := place_attained T b a
  rw [he]
  apply (place_le T a b (-p) (by simp [hp])).trans
  rw [show a - b + 2 • -p = -(b - a + 2 • p) by simp only [two_nsmul]; abel,
    euclNorm_neg]

theorem place_not_near {g : StepGrid} {T : Periods G} {T' : Periods G'}
    {m : Finset (Mark G G')} {M : ℕ} {a b : Lattice}
    (hfar : ¬ IsNear g T T' m (4 * M) a)
    {r s : ℝ} (hab : T.placeDist a b ≤ r) (hrs : r + s ≤ 4 * M) :
    ¬ IsNear g T T' m s b := by
  rintro ⟨k, hk, hkb⟩
  exact hfar ⟨k, hk, (place_triangle T a b _).trans ((add_le_add hab hkb).trans hrs)⟩

theorem norm_double (x : Lattice) : euclNorm (2 • x) = 2 * euclNorm x := by
  unfold euclNorm
  simp only [two_nsmul, Pi.add_apply, Int.cast_add]
  rw [show ∀ a b : ℝ, (a + a) ^ 2 + (b + b) ^ 2 = 4 * (a ^ 2 + b ^ 2) by
    intros; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show √(4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]

theorem centre_place_distance (g : StepGrid) (x Y : Lattice) :
    placeDist (2 • x) (g.blockPlace Y) = g.centreDist x Y := by
  unfold placeDist euclNorm StepGrid.blockPlace StepGrid.centreDist StepGrid.centre
  simp only [two_nsmul, Pi.add_apply, Pi.sub_apply, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat]
  rw [show ∀ a b c d e f : ℝ,
    (a + a - (b + 2 * c)) ^ 2 + (d + d - (e + 2 * f)) ^ 2 =
      4 * ((a - (b / 2 + c)) ^ 2 + (d - (e / 2 + f)) ^ 2) by intros; ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show √(4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  ring

theorem site_parent_place {g : StepGrid} {T : Periods G} {T' : Periods G'}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : G) :
    T.placeDist (T.sitePlace x) (g.blockPlace (T'.lift (T.blockOf g T' x))) ≤ g.side := by
  let Y := g.index (T.lift x)
  let p := T'.lift (T'.proj Y) - Y
  have hp : T'.proj p = 0 := by simp [p, T'.proj_lift]
  have hp' : T.proj (g.mat *ᵥ p) = 0 := (hc _).mpr ⟨p, hp, rfl⟩
  have he : g.blockPlace (T'.lift (T.blockOf g T' x)) =
      g.blockPlace Y + 2 • (g.mat *ᵥ p) := by
    have hY : T'.lift (T.blockOf g T' x) = Y + p := by
      change T'.lift (T'.proj Y) = _
      dsimp [p]
      abel
    rw [hY]
    ext i
    simp only [StepGrid.blockPlace, Matrix.mulVec_add, Pi.add_apply, two_nsmul]
    ring
  have h := place_le T (T.sitePlace x) (g.blockPlace (T'.lift (T.blockOf g T' x)))
    (g.mat *ᵥ p) hp'
  rw [he, sub_add_eq_sub_sub, sub_add_cancel] at h
  rw [he]
  exact h.trans ((centre_place_distance g (T.lift x) Y).le.trans
    (IndexSpread.proof g hg (T.lift x) (T.lift x)).2.1)

theorem centre_distance_eq {g : StepGrid} {T : Periods G} {T' : Periods G'}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (Y Z : G') :
    T.placeDist (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z)) =
      g.side * T'.dist Y Z := by
  have hform (p : Lattice) :
      g.blockPlace (T'.lift Y) - g.blockPlace (T'.lift Z) + 2 • (g.mat *ᵥ p) =
        2 • (g.mat *ᵥ (T'.lift Y - T'.lift Z + p)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub]
    ext i
    simp only [StepGrid.blockPlace, Pi.sub_apply, Pi.add_apply, two_nsmul]
    ring
  obtain ⟨p, hp, he⟩ := place_attained T (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z))
  obtain ⟨q, hq, rfl⟩ := (hc _).mp hp
  rw [hform, norm_double, norm_mat hg] at he
  have hY : T'.proj (-(T'.lift Y - T'.lift Z + q)) = Z - Y := by
    simp [T'.proj_lift, hq]
  have h₁ := ObsTorus.dist_le T' hY
  rw [euclNorm_neg] at h₁
  have h₂ : g.side * T'.dist Y Z ≤
      T.placeDist (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z)) := by
    rw [he]
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg g.side)]
  obtain ⟨w, hw, hnorm⟩ := exists_shortest T' Y Z
  let t := T'.lift Z - T'.lift Y - w
  have ht : T'.proj t = 0 := by simp [t, T'.proj_lift, hw]
  have htp : T.proj (g.mat *ᵥ t) = 0 := (hc _).mpr ⟨t, ht, rfl⟩
  have h₃ := place_le T (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z))
    (g.mat *ᵥ t) htp
  rw [hform, show T'.lift Y - T'.lift Z + t = -w by dsimp [t]; abel,
    norm_double, norm_mat hg, euclNorm_neg, hnorm] at h₃
  exact le_antisymm (h₃.trans_eq (by ring)) h₂

theorem mem_wide {g : StepGrid} {T : Periods G} {T' : Periods G'}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') {o Y : G'} {M : ℕ}
    (h : T.placeDist (g.blockPlace (T'.lift o)) (g.blockPlace (T'.lift Y)) ≤ M) :
    Y ∈ wide g T' M 1 {o} := by
  classical
  rw [centre_distance_eq hg hc] at h
  obtain ⟨w, hw, hnorm⟩ := exists_shortest T' o Y
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hrad : euclNorm w ≤ 1 * (M : ℝ) / g.side + 3 := by
    rw [hnorm, one_mul]
    have hh := (le_div_iff₀ hs).mpr (by linarith : T'.dist o Y * g.side ≤ M)
    linarith
  apply Finset.mem_biUnion.mpr
  refine ⟨o, by simp, Finset.mem_image.mpr ⟨T'.lift o + w, ?_, ?_⟩⟩
  · unfold planeBall
    apply Finset.mem_filter.mpr
    constructor
    · rw [Finset.mem_Icc]
      constructor <;> intro i
      all_goals
        have hc := (coord_abs_le w i).trans hrad
        have hceil := Nat.le_ceil (1 * (M : ℝ) / g.side + 3)
        obtain ⟨hlo, hup⟩ := abs_le.mp (hc.trans hceil)
      · have h' : -(⌈1 * (M : ℝ) / g.side + 3⌉₊ : ℤ) ≤ w i := by exact_mod_cast hlo
        change T'.lift o i - _ ≤ T'.lift o i + w i
        linarith
      · have h' : w i ≤ (⌈1 * (M : ℝ) / g.side + 3⌉₊ : ℤ) := by exact_mod_cast hup
        change T'.lift o i + w i ≤ T'.lift o i + _
        linarith
    · simpa only [add_sub_cancel_left] using hrad
  · rw [map_add, T'.proj_lift, hw]
    abel

theorem place_shift (T : Periods G) (a b p q : Lattice) (hp : T.proj p = 0)
    (hq : T.proj q = 0) :
    T.placeDist (a + 2 • p) (b + 2 • q) = T.placeDist a b := by
  obtain ⟨t, ht, he⟩ := place_attained T a b
  obtain ⟨u, hu, hf⟩ := place_attained T (a + 2 • p) (b + 2 • q)
  apply le_antisymm
  · rw [he]
    refine (place_le T _ _ (t + q - p) (by simp [ht, hp, hq])).trans_eq ?_
    rw [show a + 2 • p - (b + 2 • q) + 2 • (t + q - p) = a - b + 2 • t by
      simp only [two_nsmul]; abel]
  · rw [hf]
    refine (place_le T _ _ (p - q + u) (by simp [hp, hq, hu])).trans_eq ?_
    rw [show a - b + 2 • (p - q + u) = a + 2 • p - (b + 2 • q) + 2 • u by
      simp only [two_nsmul]; abel]

theorem plane_place_le (T : Periods G) (a b : Lattice) :
    T.placeDist a b ≤ placeDist a b := by
  simpa [placeDist] using place_le T a b 0 (map_zero _)

theorem edgePlace_project_shift (T : Periods G) (z : Lattice) (i : Fin 2) :
    T.bondPlace (T.proj z, i) = edgePlace (z, i) + 2 • (T.lift (T.proj z) - z) := by
  ext j
  simp [Periods.bondPlace, edgePlace]
  ring

theorem coarsePlace_project_shift {g : StepGrid} (T' : Periods G') (z : Lattice) (i : Fin 2) :
    g.coarsePlace (T'.lift (T'.proj z), i) =
      g.coarsePlace (z, i) + 2 • (g.mat *ᵥ (T'.lift (T'.proj z) - z)) := by
  have he : edgePlace (T'.lift (T'.proj z), i) =
      edgePlace (z, i) + 2 • (T'.lift (T'.proj z) - z) := by
    ext j
    simp [edgePlace]
    ring
  unfold StepGrid.coarsePlace
  rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
  ext j
  simp
  ring

theorem bond_base_le (T : Periods G) (e : EdgeOf G) :
    T.placeDist (T.bondPlace e) (T.sitePlace e.1) ≤ 1 / 2 := by
  apply (plane_place_le T _ _).trans
  unfold placeDist Periods.bondPlace Periods.sitePlace
  rw [show edgePlace (T.lift e.1, e.2) - 2 • T.lift e.1 = unitStep e.2 by
    ext j; simp [edgePlace]]
  rw [ObsEnergy.unit_length]

theorem bond_tip_le (T : Periods G) (e : EdgeOf G) :
    T.placeDist (T.bondPlace e) (T.sitePlace (T.tip e)) ≤ 1 / 2 := by
  let z := T.lift e.1 + unitStep e.2
  have hz : T.proj z = T.tip e := by simp [z, Periods.tip, Periods.step, T.proj_lift]
  have hp : T.proj (T.lift (T.tip e) - z) = 0 := by rw [map_sub, T.proj_lift, hz, sub_self]
  have hs : T.sitePlace (T.tip e) = 2 • z + 2 • (T.lift (T.tip e) - z) := by
    rw [← nsmul_add, show z + (T.lift (T.tip e) - z) = T.lift (T.tip e) by abel]
    rfl
  have he := place_shift T (T.bondPlace e) (2 • z) 0 (T.lift (T.tip e) - z)
    (map_zero _) hp
  simp only [nsmul_zero, add_zero] at he
  rw [show T.sitePlace (T.tip e) = 2 • z + 2 • (T.lift (T.tip e) - z) from hs, he]
  apply (plane_place_le T _ _).trans
  unfold placeDist Periods.bondPlace
  rw [show edgePlace (T.lift e.1, e.2) - 2 • z = -unitStep e.2 by
    ext j; simp [edgePlace, z]; ring, euclNorm_neg, ObsEnergy.unit_length]

theorem coarse_base_le {g : StepGrid} (hg : g.IsLawful)
    (T : Periods G) (T' : Periods G') (f : EdgeOf G') :
    T.placeDist (g.coarsePlace (T'.lift f.1, f.2)) (g.blockPlace (T'.lift f.1)) ≤ g.side / 2 := by
  apply (plane_place_le T _ _).trans
  have he : edgePlace (T'.lift f.1, f.2) = 2 • T'.lift f.1 + unitStep f.2 := by
    ext j
    simp [edgePlace]
  unfold placeDist StepGrid.coarsePlace StepGrid.blockPlace
  rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hdiff : (fun μ => g.twiceCentre μ +
    (2 • (g.mat *ᵥ T'.lift f.1) + g.mat *ᵥ unitStep f.2) μ) -
    (fun μ => g.twiceCentre μ + 2 * (g.mat *ᵥ T'.lift f.1) μ) =
      g.mat *ᵥ unitStep f.2 := by
    ext j
    simp
  rw [hdiff, norm_mat hg, ObsEnergy.unit_length, mul_one]

theorem coarse_tip_le {g : StepGrid} {T : Periods G} {T' : Periods G'}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (f : EdgeOf G') :
    T.placeDist (g.coarsePlace (T'.lift f.1, f.2))
      (g.blockPlace (T'.lift (T'.tip f))) ≤ g.side / 2 := by
  let z := T'.lift f.1 + unitStep f.2
  let p := T'.lift (T'.tip f) - z
  have hz : T'.proj z = T'.tip f := by simp [z, Periods.tip, Periods.step, T'.proj_lift]
  have hp : T'.proj p = 0 := by simp [p, T'.proj_lift, hz]
  have hq : T.proj (g.mat *ᵥ p) = 0 := (hc _).mpr ⟨p, hp, rfl⟩
  have he : g.blockPlace (T'.lift (T'.tip f)) = g.blockPlace z + 2 • (g.mat *ᵥ p) := by
    rw [show T'.lift (T'.tip f) = z + p by dsimp [p]; abel]
    ext j
    simp [StepGrid.blockPlace, Matrix.mulVec_add]
    ring
  rw [he, ← show T.placeDist (g.coarsePlace (T'.lift f.1, f.2)) (g.blockPlace z) =
    T.placeDist (g.coarsePlace (T'.lift f.1, f.2))
      (g.blockPlace z + 2 • (g.mat *ᵥ p)) by
    simpa using (place_shift T (g.coarsePlace (T'.lift f.1, f.2)) (g.blockPlace z)
      0 (g.mat *ᵥ p) (map_zero _) hq).symm]
  apply (plane_place_le T _ _).trans
  have hf : g.coarsePlace (T'.lift f.1, f.2) - g.blockPlace z = -(g.mat *ᵥ unitStep f.2) := by
    have hp' : edgePlace (T'.lift f.1, f.2) = 2 • T'.lift f.1 + unitStep f.2 := by
      ext j
      simp [edgePlace]
    unfold StepGrid.coarsePlace StepGrid.blockPlace
    rw [hp', Matrix.mulVec_add, Matrix.mulVec_smul]
    dsimp [z]
    rw [Matrix.mulVec_add]
    ext j
    simp
    ring
  rw [placeDist, hf, euclNorm_neg, norm_mat hg, ObsEnergy.unit_length, mul_one]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')

/-- Doubled fine coordinates of a row. -/
@[expose] def row_location (h : RowOf G ⊕ G') : Lattice :=
  rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)

theorem row_location_at (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {h : RowOf G ⊕ G'} {o : G'} (hh : X.IsRowAt h o) :
    X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X h) ≤ X.g.side + 1 / 2 := by
  cases h with
  | inl r =>
    change X.T.blockOf X.g X.T' r.2.1 = o ∨
      X.T.blockOf X.g X.T' (X.T.tip r.2) = o at hh
    change X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.bondPlace r.2) ≤ _
    rcases hh with hh | hh
    · rw [← hh, place_symm]
      exact (place_triangle X.T _ (X.T.sitePlace r.2.1) _).trans
        (by linarith [site_parent_place hg hc r.2.1, bond_base_le X.T r.2])
    · rw [← hh, place_symm]
      exact (place_triangle X.T _ (X.T.sitePlace (X.T.tip r.2)) _).trans
        (by linarith [site_parent_place hg hc (X.T.tip r.2), bond_tip_le X.T r.2])
  | inr Y =>
    change Y = o at hh
    subst Y
    have h := plane_place_le X.T (X.g.blockPlace (X.T'.lift o)) (X.g.blockPlace (X.T'.lift o))
    change X.T.placeDist _ _ ≤ _
    exact h.trans (by simp [placeDist, euclNorm]; positivity)

theorem root_place_bound {e f : EdgeOf G} (h : X.ker.root e f ≠ 0) :
    X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) ≤ cutRange X.M := by
  classical
  let lift := fun e : EdgeOf G => (X.T.lift e.1, e.2)
  let proj := fun e : EdgeOf Lattice => (X.T.proj e.1, e.2)
  have h' : foldKernel lift proj X.cutO.root e f ≠ 0 := h
  obtain ⟨z, hz, hn⟩ := ObsEnergy.foldKernel_ne_zero h'
  have hcut : placeDist (edgePlace (lift e)) (edgePlace z) ≤ cutRange X.M := by
    by_contra! hh
    exact hn (by simp [StepData.cutO, StepOps.cut, not_le.mpr hh])
  have hp : X.T.proj (X.T.lift (X.T.proj z.1) - z.1) = 0 := by simp [X.T.proj_lift]
  rw [← hz]
  change X.T.placeDist (edgePlace (lift e)) (X.T.bondPlace (X.T.proj z.1, z.2)) ≤ _
  rw [edgePlace_project_shift]
  have he := place_shift X.T (edgePlace (lift e)) (edgePlace z) 0
    (X.T.lift (X.T.proj z.1) - z.1) (map_zero _) hp
  rw [nsmul_zero, add_zero] at he
  exact (he.trans_le (plane_place_le X.T _ _)).trans hcut

theorem rowK_place_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) {h : RowOf G ⊕ G'} {x : G}
    (hne : X.rowK h x ≠ 0) :
    X.T.placeDist (row_location X h) (X.T.sitePlace x) ≤ cutRange X.M + X.g.side + 1 := by
  classical
  cases h with
  | inl r =>
    change rowKer X.T.step X.S.c₀ X.ker.root r x ≠ 0 at hne
    unfold rowKer at hne
    have hb {f : EdgeOf G} (hf : gradKer X.T.step f x ≠ 0) :
        X.T.placeDist (X.T.bondPlace f) (X.T.sitePlace x) ≤ 1 / 2 := by
      rcases ObsEnergy.gradKer_ne_zero hf with rfl | he
      · exact bond_base_le X.T f
      · rw [he]
        exact bond_tip_le X.T f
    split_ifs at hne with hi
    · have hf := hb (right_ne_zero_of_mul hne)
      have hc' : (0 : ℝ) ≤ cutRange X.M := Nat.cast_nonneg _
      have hs' : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
      exact hf.trans (by linarith)
    · have hex : ∃ f, X.ker.root r.2 f * gradKer X.T.step f x ≠ 0 := by
        by_contra! hz
        apply hne
        unfold kerMul
        exact (tsum_congr hz).trans tsum_zero
      obtain ⟨f, hf⟩ := hex
      exact (place_triangle X.T (X.T.bondPlace r.2) (X.T.bondPlace f)
        (X.T.sitePlace x)).trans (by
        linarith [root_place_bound X (left_ne_zero_of_mul hf), hb (right_ne_zero_of_mul hf),
          Nat.cast_nonneg (α := ℝ) X.g.side])
  | inr Y =>
    let e := ObsEnergy.blockSiteEquiv hg hc
    obtain ⟨⟨Z, k⟩, hk⟩ := e.surjective x
    have hx : X.T.siteOf X.g X.T' Z k = x :=
      (ObsEnergy.blockSiteEquiv_apply hg hc (Z,k)).symm.trans hk
    have he : X.ker.avg Y x = if Z = Y then X.g.weight k else 0 := by
      rw [← hk]
      change foldKernel X.T'.lift X.T.proj X.O.avg Y (e (Z,k)) = _
      rw [havg]
      exact ObsEnergy.avg_at_site hg hc Y Z k
    have hZY : Z = Y := by
      by_contra hZY
      apply hne
      change -X.ker.avg Y x = 0
      simp [he, hZY]
    have hpar : X.T.blockOf X.g X.T' x = Y := by
      rw [← hx, LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Z k.property, hZY]
    have hd := site_parent_place hg hc x
    rw [hpar, place_symm] at hd
    exact hd.trans (by linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M)])

private theorem mem_sites (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {B : Finset G'} {x : G} (h : X.T.blockOf X.g X.T' x ∈ B) : x ∈ X.sites B := by
  classical
  let e := ObsEnergy.blockSiteEquiv hg hc
  obtain ⟨⟨Y, k⟩, hk⟩ := e.surjective x
  have hx : X.T.siteOf X.g X.T' Y k = x :=
    (ObsEnergy.blockSiteEquiv_apply hg hc (Y,k)).symm.trans hk
  rw [← hx, LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y k.property] at h
  exact Finset.mem_biUnion.mpr ⟨Y, h, Finset.mem_image.mpr ⟨k, k.property, hx⟩⟩

theorem free_of_local (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (s : StepState n G G') (o : G') (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) {x : G}
    (hx : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace x) ≤ X.M / 2)
    (hM : 2 * (X.g.side : ℝ) ≤ X.M) :
    x ∈ X.free s.B s.m := by
  classical
  apply Finset.mem_filter.mpr
  constructor
  · apply mem_sites X hg hc
    apply hB
    apply mem_wide hg hc
    exact (place_triangle X.T _ (X.T.sitePlace x) _).trans (by
      linarith [site_parent_place hg hc x])
  · apply place_not_near (g := X.g) (T' := X.T') (M := X.M) hfar hx
    linarith [Nat.cast_nonneg (α := ℝ) X.M]

theorem fixed_not_local (s : StepState n G G') (o : G')
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) {x : G}
    (hx : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace x) ≤ X.M)
    (hf : x ∈ X.fixed s.B s.m) : False := by
  classical
  exact (place_not_near (g := X.g) (T' := X.T') (M := X.M) hfar hx (by linarith))
    (Finset.mem_filter.mp hf).2

theorem row_of_local (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (s : StepState n G G') (o : G') (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) {h : RowOf G ⊕ G'}
    (hh : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X h) ≤ X.M / 3)
    (hM : 6 * ((X.g.side : ℝ) + 1) ≤ X.M) :
    h ∈ X.rows s.B s.m := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨?_, place_not_near (g := X.g) (T' := X.T') (M := X.M) hfar hh ?_⟩
  · cases h with
    | inl r =>
      change X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.bondPlace r.2) ≤ _ at hh
      have hbase : X.T.placeDist (X.g.blockPlace (X.T'.lift o))
          (X.T.sitePlace r.2.1) ≤ X.M / 2 :=
        (place_triangle X.T _ (X.T.bondPlace r.2) _).trans
          (by linarith [bond_base_le X.T r.2])
      have htip : X.T.placeDist (X.g.blockPlace (X.T'.lift o))
          (X.T.sitePlace (X.T.tip r.2)) ≤ X.M / 2 :=
        (place_triangle X.T _ (X.T.bondPlace r.2) _).trans
          (by linarith [bond_tip_le X.T r.2])
      have hx := (Finset.mem_filter.mp (free_of_local X hg hc s o hB hfar hbase
        (by linarith))).1
      have hy := (Finset.mem_filter.mp (free_of_local X hg hc s o hB hfar htip
        (by linarith))).1
      simp [StepOn.edges, Periods.bondsIn, hx, hy]
    | inr Y =>
      have hY : Y ∈ wide X.g X.T' X.M 1 {o} := mem_wide hg hc
        (hh.trans (by linarith [Nat.cast_nonneg (α := ℝ) X.M]))
      simpa using hB hY
  · linarith [Nat.cast_nonneg (α := ℝ) X.M]

theorem cov_place_bound (s : StepState n G G') {x y : G}
    (h : X.covK s.B s.m x y ≠ 0) : X.T.dist x y ≤ X.range := by
  classical
  by_contra! hn
  have hn' : ¬ X.T.dist y x ≤ X.range := by
    rw [ObsEnergy.dist_symm]
    exact not_le.mpr hn
  have he1 : x ∉ window X.T.dist (X.free s.B s.m) X.range y := by
    simp [window, not_le.mpr hn]
  have he2 : y ∉ window X.T.dist (X.free s.B s.m) X.range x := by simp [window, hn']
  apply h
  simp [StepOn.covK, windowCov, windowInv, he1, he2]

theorem site_place_le_dist (x y : G) :
    X.T.placeDist (X.T.sitePlace x) (X.T.sitePlace y) ≤ X.T.dist x y := by
  obtain ⟨z, hz, hnorm⟩ := exists_shortest X.T x y
  let p := X.T.lift y - X.T.lift x - z
  have hp : X.T.proj p = 0 := by simp [p, X.T.proj_lift, hz]
  have h := place_le X.T (X.T.sitePlace x) (X.T.sitePlace y) p hp
  rw [show X.T.sitePlace x - X.T.sitePlace y + 2 • p = 2 • -z by
    unfold Periods.sitePlace
    rw [← nsmul_sub, ← nsmul_add]
    congr 1
    dsimp [p]
    abel, norm_double, euclNorm_neg, hnorm] at h
  exact h.trans_eq (by ring)

theorem cutRange_le : (cutRange X.M : ℝ) ≤ (X.M : ℝ) / 1000000 := by
  have h : cutRange X.M * 1000000 ≤ X.M := by
    unfold cutRange
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self X.M _
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast h

theorem range_le : (X.range : ℝ) ≤ (X.M : ℝ) / 100000 := by
  unfold StepData.range
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast Nat.div_mul_le_self X.M (10 ^ 5)

/-- The read columns of a row in the far region are free, and the read rows in a window
around such a column are selected. -/
theorem local_stencil (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (s : StepState n G G') (o : G')
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) {h : RowOf G ⊕ G'}
    (hh : X.IsRowAt h o) (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M) :
    h ∈ X.rows s.B s.m ∧
    (∀ x, X.rowK h x ≠ 0 → x ∈ X.free s.B s.m) ∧
    ∀ x, X.rowK h x ≠ 0 → ∀ y, X.covK s.B s.m x y ≠ 0 →
      ∀ r, X.rowK r y ≠ 0 → r ∈ X.rows s.B s.m ∧
        X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X r) ≤ X.M / 10 ∧
        ∀ z, X.rowK r z ≠ 0 → z ∈ X.free s.B s.m := by
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  have hr := row_location_at X hg hc hh
  have hcut := cutRange_le X
  have hrange := range_le X
  have hxloc (x : G) (hx : X.rowK h x ≠ 0) :
      X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace x) ≤ X.M / 100 :=
    (place_triangle X.T _ (row_location X h) _).trans
      (by linarith [rowK_place_bound X hg hc havg hx])
  refine ⟨row_of_local X hg hc s o hB hfar (hr.trans (by linarith)) (by linarith),
    fun x hx => free_of_local X hg hc s o hB hfar ((hxloc x hx).trans (by linarith))
      (by linarith), ?_⟩
  intro x hx y hy r hr'
  have hyclose := (place_triangle X.T (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace x)
    (X.T.sitePlace y)).trans (add_le_add (hxloc x hx)
      ((site_place_le_dist X x y).trans (cov_place_bound X s hy)))
  have hrclose : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X r) ≤ X.M / 10 := by
    have hr'loc := rowK_place_bound X hg hc havg hr'
    rw [place_symm] at hr'loc
    exact (place_triangle X.T _ (X.T.sitePlace y) _).trans (by linarith)
  refine ⟨row_of_local X hg hc s o hB hfar (hrclose.trans (by linarith)) (by linarith),
    hrclose, ?_⟩
  intro z hz
  exact free_of_local X hg hc s o hB hfar
    ((place_triangle X.T _ (row_location X r) _).trans
      (by linarith [rowK_place_bound X hg hc havg hz])) (by linarith)

@[expose] def coarse_location (e : EdgeOf G') : Lattice :=
  X.g.coarsePlace (X.T'.lift e.1, e.2)

private theorem coarse_lift_le (hc : X.T.IsCoarse X.g X.T') (a z : Lattice) (i : Fin 2) :
    X.T.placeDist a (coarse_location X (X.T'.proj z,i)) ≤
      placeDist a (X.g.coarsePlace (z,i)) := by
  let q := X.T'.lift (X.T'.proj z) - z
  have hq : X.T'.proj q = 0 := by simp [q, X.T'.proj_lift]
  have hp : X.T.proj (X.g.mat *ᵥ q) = 0 := (hc _).mpr ⟨q,hq,rfl⟩
  unfold coarse_location
  rw [coarsePlace_project_shift]
  have he := place_shift X.T a (X.g.coarsePlace (z,i)) 0 (X.g.mat *ᵥ q)
    (map_zero _) hp
  simp only [nsmul_zero, add_zero] at he
  exact he.trans_le (plane_place_le X.T _ _)

theorem coarseRoot_place_bound (hc : X.T.IsCoarse X.g X.T') {e f : EdgeOf G'}
    (h : X.ker.root' e f ≠ 0) :
    X.T.placeDist (coarse_location X e) (coarse_location X f) ≤ cutRange X.M := by
  classical
  let l := fun e : EdgeOf G' => (X.T'.lift e.1,e.2)
  let p := fun e : EdgeOf Lattice => (X.T'.proj e.1,e.2)
  have h' : foldKernel l p X.cutO.root' e f ≠ 0 := h
  obtain ⟨⟨z,i⟩, hz, hn⟩ := ObsEnergy.foldKernel_ne_zero h'
  change (X.T'.proj z,i) = f at hz
  have hcut : placeDist (coarse_location X e) (X.g.coarsePlace (z,i)) ≤ cutRange X.M := by
    by_contra! hh
    change (cutRange X.M : ℝ) < placeDist (X.g.coarsePlace (X.T'.lift e.1,e.2))
      (X.g.coarsePlace (z,i)) at hh
    exact hn (by simp [StepData.cutO, StepOps.cut, l, not_le.mpr hh])
  rw [← hz]
  exact (coarse_lift_le X hc _ z i).trans hcut

theorem isoM_place_bound (hc : X.T.IsCoarse X.g X.T') {h : RowOf G ⊕ G'} {r : RowOf G'}
    (hne : X.ker.isoM h r ≠ 0) :
    X.T.placeDist (row_location X h) (coarse_location X r.2) ≤ cutRange X.M := by
  classical
  let l : RowOf G ⊕ G' → RowOf Lattice ⊕ Lattice :=
    Sum.map (Prod.map id (fun e => (X.T.lift e.1,e.2))) X.T'.lift
  let p : RowOf Lattice → RowOf G' :=
    Prod.map id (fun e => (X.T'.proj e.1,e.2))
  have h' : foldKernel l p X.cutO.isoM h r ≠ 0 := hne
  obtain ⟨⟨j,z,i⟩, hz, hn⟩ := ObsEnergy.foldKernel_ne_zero h'
  change (j,X.T'.proj z,i) = r at hz
  have hcut : placeDist (row_location X h) (X.g.coarsePlace (z,i)) ≤ cutRange X.M := by
    by_contra! hh
    cases h with
    | inl ρ =>
      change (cutRange X.M : ℝ) < placeDist (edgePlace (X.T.lift ρ.2.1,ρ.2.2))
        (X.g.coarsePlace (z,i)) at hh
      exact hn (by simp [StepData.cutO, StepOps.cut, l, not_le.mpr hh])
    | inr Y =>
      change (cutRange X.M : ℝ) < placeDist (X.g.blockPlace (X.T'.lift Y))
        (X.g.coarsePlace (z,i)) at hh
      exact hn (by simp [StepData.cutO, StepOps.cut, l, not_le.mpr hh])
  rw [← hz]
  exact (coarse_lift_le X hc _ z i).trans hcut

end SigmaModel.FarResidual
