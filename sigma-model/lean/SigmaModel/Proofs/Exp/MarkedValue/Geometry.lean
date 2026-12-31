module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients
public import SigmaModel.Proofs.Obs.Grid.IndexSpread
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-!
# Place estimates for MarkedValue (L1235–L1237, L1566–L1575)
-/

public section

namespace SigmaModel.MarkedValue

open Classical Finset ObsTorus
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem place_bound (T : Periods G) (a b z : Lattice) (hz : T.proj z = 0) :
    T.placeDist a b ≤ euclNorm (a - b + 2 • z) / 2 :=
  ciInf_le (f := fun p : {z : Lattice // T.proj z = 0} =>
    euclNorm (a - b + 2 • (p : Lattice)) / 2)
    ⟨0, by rintro _ ⟨p, rfl⟩; exact div_nonneg (euclNorm_nonneg _) (by norm_num)⟩ ⟨z, hz⟩

theorem place_bound_zero (T : Periods G) (a b : Lattice) :
    T.placeDist a b ≤ euclNorm (a - b) / 2 := by
  simpa using place_bound T a b 0 (map_zero _)

private theorem norm_nat_sq (v : Lattice) :
    euclNorm v = √(((v 0).natAbs ^ 2 + (v 1).natAbs ^ 2 : ℕ) : ℝ) := by
  simp [euclNorm, Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem place_min (T : Periods G) (a b : Lattice) :
    ∃ z, T.proj z = 0 ∧ euclNorm (a - b + 2 • z) / 2 = T.placeDist a b := by
  let I := {z : Lattice // T.proj z = 0}
  let _ : Nonempty I := ⟨⟨0, map_zero _⟩⟩
  let f (z : I) := ((a - b + 2 • z.val) 0).natAbs ^ 2 + ((a - b + 2 • z.val) 1).natAbs ^ 2
  have he : ∃ j, ∃ z : I, f z = j := ⟨_, ⟨0, map_zero _⟩, rfl⟩
  obtain ⟨z, hz⟩ := Nat.find_spec he
  refine ⟨z, z.property, le_antisymm ?_ (place_bound T a b z z.property)⟩
  apply le_ciInf
  intro w
  rw [norm_nat_sq, norm_nat_sq]
  have hw := Nat.find_min' he ⟨w, rfl⟩
  rw [← hz] at hw
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hw)) (by norm_num)

theorem place_triangle (T : Periods G) (a b c : Lattice) :
    T.placeDist a c ≤ T.placeDist a b + T.placeDist b c := by
  obtain ⟨p, hp, h₁⟩ := place_min T a b
  obtain ⟨q, hq, h₂⟩ := place_min T b c
  refine (place_bound T a c (p + q) (by simp [hp, hq])).trans ?_
  rw [← h₁, ← h₂, show a - c + 2 • (p + q) =
    (a - b + 2 • p) + (b - c + 2 • q) by rw [nsmul_add]; abel]
  linarith [euclNorm_add_le (a - b + 2 • p) (b - c + 2 • q)]

theorem place_symm (T : Periods G) (a b : Lattice) : T.placeDist a b = T.placeDist b a := by
  suffices h : ∀ a b, T.placeDist a b ≤ T.placeDist b a from le_antisymm (h a b) (h b a)
  intro a b
  obtain ⟨z, hz, h⟩ := place_min T b a
  refine (place_bound T a b (-z) (by simp [hz])).trans ?_
  rw [show a - b + 2 • -z = -(b - a + 2 • z) by simp only [two_nsmul]; abel,
    euclNorm_neg, h]

private theorem place_shift_le (T : Periods G) (a b p q : Lattice)
    (hp : T.proj p = 0) (hq : T.proj q = 0) :
    T.placeDist (a + 2 • p) (b + 2 • q) ≤ T.placeDist a b := by
  obtain ⟨z, hz, he⟩ := place_min T a b
  have hproj : T.proj (z + q - p) = 0 := by simp [hz, hp, hq]
  refine (place_bound T _ _ (z + q - p) hproj).trans ?_
  rw [show a + 2 • p - (b + 2 • q) + 2 • (z + q - p) = a - b + 2 • z by
    simp only [nsmul_add, nsmul_sub]; abel, he]

theorem place_shift (T : Periods G) (a b p q : Lattice) (hp : T.proj p = 0)
    (hq : T.proj q = 0) : T.placeDist (a + 2 • p) (b + 2 • q) = T.placeDist a b := by
  apply le_antisymm (place_shift_le T a b p q hp hq)
  have h := place_shift_le T (a + 2 • p) (b + 2 • q) (-p) (-q)
    (by simp [hp]) (by simp [hq])
  rw [show a + 2 • p + 2 • -p = a by simp only [two_nsmul]; abel,
    show b + 2 • q + 2 • -q = b by simp only [two_nsmul]; abel] at h
  exact h

theorem norm_two (a : Lattice) : euclNorm (2 • a) = 2 * euclNorm a := by
  unfold euclNorm
  simp only [two_nsmul, Pi.add_apply, Int.cast_add]
  rw [show ∀ a b : ℝ, (a + a) ^ 2 + (b + b) ^ 2 = 4 * (a ^ 2 + b ^ 2) by
    intros; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem site_place_dist (T : Periods G) (x y : G) :
    T.placeDist (T.sitePlace x) (T.sitePlace y) = T.dist x y := by
  obtain ⟨z, hz, hd⟩ := exists_shortest T x y
  have hp : T.proj (T.lift y - T.lift x - z) = 0 := by simp [T.proj_lift, hz]
  have h₁ := place_bound T (T.sitePlace x) (T.sitePlace y) _ hp
  rw [show T.sitePlace x - T.sitePlace y + 2 • (T.lift y - T.lift x - z) =
      2 • -z by unfold Periods.sitePlace; simp only [two_nsmul]; abel,
    norm_two, euclNorm_neg, hd] at h₁
  refine le_antisymm (by linarith) ?_
  obtain ⟨p, hp, h⟩ := place_min T (T.sitePlace x) (T.sitePlace y)
  have h₂ := dist_le T (x := x) (y := y) (z := T.lift y - T.lift x - p) (by simp [T.proj_lift, hp])
  rw [show T.sitePlace x - T.sitePlace y + 2 • p =
    2 • -(T.lift y - T.lift x - p) by
      unfold Periods.sitePlace
      simp only [two_nsmul]
      abel, norm_two, euclNorm_neg] at h
  linarith [h₂]

variable {g : StepGrid} {T : Periods G} {T' : Periods G'}

private theorem edge_eq (e : EdgeOf Lattice) :
    edgePlace e = 2 • e.1 + unitStep e.2 := by
  ext i
  simp [edgePlace, two_mul]

private theorem unit_norm (i : Fin 2) : euclNorm (unitStep i) = 1 := by
  fin_cases i <;> simp [euclNorm, unitStep]

theorem bond_base_bound (T : Periods G) (e : EdgeOf G) :
    T.placeDist (T.bondPlace e) (T.sitePlace e.1) ≤ 1 / 2 := by
  refine (place_bound_zero T _ _).trans ?_
  rw [Periods.bondPlace, edge_eq, Periods.sitePlace, add_sub_cancel_left, unit_norm]

theorem site_proj_place (T : Periods G) (x : Lattice) (a : Lattice) :
    T.placeDist (T.sitePlace (T.proj x)) a = T.placeDist (2 • x) a := by
  have he : T.sitePlace (T.proj x) = 2 • x + 2 • (T.lift (T.proj x) - x) := by
    simp only [Periods.sitePlace, nsmul_sub]
    abel
  rw [he, ← add_zero a]
  simpa only [nsmul_zero, add_zero] using
    place_shift T (2 • x) a (T.lift (T.proj x) - x) 0
      (by simp [T.proj_lift]) (map_zero _)

theorem bond_proj_place (T : Periods G) (x : Lattice) (i : Fin 2) (a : Lattice) :
    T.placeDist (T.bondPlace (T.proj x, i)) a = T.placeDist (edgePlace (x, i)) a := by
  have he : T.bondPlace (T.proj x, i) =
      edgePlace (x, i) + 2 • (T.lift (T.proj x) - x) := by
    simp only [Periods.bondPlace, edge_eq, nsmul_sub]
    abel
  rw [he]
  simpa only [nsmul_zero, add_zero] using
    place_shift T (edgePlace (x, i)) a (T.lift (T.proj x) - x) 0
      (by simp [T.proj_lift]) (map_zero _)

theorem bond_tip_bound (T : Periods G) (e : EdgeOf G) :
    T.placeDist (T.bondPlace e) (T.sitePlace (T.tip e)) ≤ 1 / 2 := by
  rw [place_symm]
  have h : T.tip e = T.proj (T.lift e.1 + unitStep e.2) := by
    simp [Periods.tip, Periods.step, T.proj_lift]
  rw [h, site_proj_place]
  refine (place_bound_zero T _ _).trans ?_
  rw [Periods.bondPlace, edge_eq]
  rw [show 2 • (T.lift e.1 + unitStep e.2) - (2 • T.lift e.1 + unitStep e.2) =
    unitStep e.2 by simp only [two_nsmul]; abel, unit_norm]

theorem block_shift_eq (g : StepGrid) (Y Z : Lattice) :
    g.blockPlace (Y + Z) = g.blockPlace Y + 2 • (g.mat *ᵥ Z) := by
  ext i
  simp [StepGrid.blockPlace, Matrix.mulVec_add]
  ring

theorem coarse_eq (g : StepGrid) (e : EdgeOf Lattice) :
    g.coarsePlace e = g.blockPlace e.1 + g.mat *ᵥ unitStep e.2 := by
  unfold StepGrid.coarsePlace
  rw [edge_eq, two_nsmul, Matrix.mulVec_add, Matrix.mulVec_add]
  ext i
  simp [StepGrid.blockPlace]
  ring

theorem block_proj_place (hc : T.IsCoarse g T') (Y a : Lattice) :
    T.placeDist (g.blockPlace (T'.lift (T'.proj Y))) a = T.placeDist (g.blockPlace Y) a := by
  let p := T'.lift (T'.proj Y) - Y
  have hp : T.proj (g.mat *ᵥ p) = 0 := (hc _).mpr ⟨p, by simp [p, T'.proj_lift], rfl⟩
  have he : T'.lift (T'.proj Y) = Y + p := by dsimp [p]; abel
  rw [he, block_shift_eq]
  simpa only [nsmul_zero, add_zero] using
    place_shift T (g.blockPlace Y) a (g.mat *ᵥ p) 0 hp (map_zero _)

theorem coarse_proj_place (hc : T.IsCoarse g T') (Y a : Lattice) (i : Fin 2) :
    T.placeDist (g.coarsePlace (T'.lift (T'.proj Y), i)) a =
      T.placeDist (g.coarsePlace (Y, i)) a := by
  let p := T'.lift (T'.proj Y) - Y
  have hp : T.proj (g.mat *ᵥ p) = 0 := (hc _).mpr ⟨p, by simp [p, T'.proj_lift], rfl⟩
  have he : T'.lift (T'.proj Y) = Y + p := by dsimp [p]; abel
  rw [he]
  rw [show g.coarsePlace (Y + p, i) = g.coarsePlace (Y, i) + 2 • (g.mat *ᵥ p) by
    rw [coarse_eq, block_shift_eq, coarse_eq]; abel]
  simpa only [nsmul_zero, add_zero] using
    place_shift T (g.coarsePlace (Y, i)) a (g.mat *ᵥ p) 0 hp (map_zero _)

theorem coarse_base_bound (hg : g.IsLawful) (f : EdgeOf G') :
    T.placeDist (g.coarsePlace (T'.lift f.1, f.2)) (g.blockPlace (T'.lift f.1)) ≤ g.side := by
  refine (place_bound_zero T _ _).trans ?_
  rw [coarse_eq, add_sub_cancel_left, norm_mat hg, unit_norm, mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) g.side]

theorem coarse_tip_bound (hg : g.IsLawful) (hc : T.IsCoarse g T') (f : EdgeOf G') :
    T.placeDist (g.coarsePlace (T'.lift f.1, f.2)) (g.blockPlace (T'.lift (T'.tip f))) ≤
      g.side := by
  rw [place_symm]
  have h : T'.tip f = T'.proj (T'.lift f.1 + unitStep f.2) := by
    simp [Periods.tip, Periods.step, T'.proj_lift]
  rw [h, block_proj_place hc]
  refine (place_bound_zero T _ _).trans ?_
  rw [block_shift_eq, coarse_eq, add_sub_add_left_eq_sub,
    two_nsmul, add_sub_cancel_right, norm_mat hg, unit_norm, mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) g.side]

private theorem centre_norm (g : StepGrid) (x Y : Lattice) :
    euclNorm (2 • x - g.blockPlace Y) = 2 * g.centreDist x Y := by
  have h (i : Fin 2) : (((2 • x - g.blockPlace Y : Lattice) i : ℤ) : ℝ) =
      2 * ((x i : ℝ) - g.centre Y i) := by
    simp [StepGrid.centre, StepGrid.blockPlace, Pi.sub_apply]
    ring
  unfold euclNorm StepGrid.centreDist
  rw [h 0, h 1, show ∀ a b : ℝ, (2 * a) ^ 2 + (2 * b) ^ 2 = 4 * (a ^ 2 + b ^ 2) from
    fun a b => by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem site_parent_bound (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : G) :
    T.placeDist (T.sitePlace x) (g.blockPlace (T'.lift (T.blockOf g T' x))) ≤ g.side := by
  rw [place_symm]
  change T.placeDist (g.blockPlace (T'.lift (T'.proj (g.index (T.lift x)))))
    (T.sitePlace x) ≤ _
  rw [block_proj_place hc, place_symm]
  refine (place_bound_zero T _ _).trans ?_
  rw [Periods.sitePlace, centre_norm]
  linarith [(IndexSpread.proof g hg (T.lift x) (T.lift x)).2.1]

theorem block_base_bound (hg : g.IsLawful) (Y : G') :
    T.placeDist (T.sitePlace (T.blockBase g T' Y)) (g.blockPlace (T'.lift Y)) ≤ g.side := by
  change T.placeDist (T.sitePlace (T.proj (g.mat *ᵥ T'.lift Y + 0))) _ ≤ _
  rw [add_zero, site_proj_place]
  refine (place_bound_zero T _ _).trans ?_
  rw [centre_norm]
  have h := (IndexSpread.proof g hg (0 : Lattice) 0).2.1
  rw [hg.origin] at h
  have he : g.centreDist (g.mat *ᵥ T'.lift Y) (T'.lift Y) = g.centreDist 0 0 := by
    unfold StepGrid.centreDist StepGrid.centre
    simp
  rw [he]
  linarith

theorem centres_dist (hg : g.IsLawful) (hc : T.IsCoarse g T') (Y Z : G') :
    T.placeDist (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z)) =
      (g.side : ℝ) * T'.dist Y Z := by
  have he (p : Lattice) : g.blockPlace (T'.lift Y) - g.blockPlace (T'.lift Z) +
      2 • (g.mat *ᵥ p) = 2 • (g.mat *ᵥ (T'.lift Y - T'.lift Z + p)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, nsmul_add, nsmul_sub]
    ext i
    simp [StepGrid.blockPlace, two_mul]
  obtain ⟨p, hp, hd⟩ := exists_shortest T' Y Z
  have hp' : T'.proj (T'.lift Z - T'.lift Y - p) = 0 := by simp [T'.proj_lift, hp]
  have h₁ := place_bound T (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z))
    (g.mat *ᵥ (T'.lift Z - T'.lift Y - p)) ((hc _).mpr ⟨_, hp', rfl⟩)
  rw [he, norm_two, norm_mat hg, show T'.lift Y - T'.lift Z +
    (T'.lift Z - T'.lift Y - p) = -p by abel, euclNorm_neg, hd] at h₁
  refine le_antisymm (by linarith) ?_
  obtain ⟨z, hz, hh⟩ := place_min T (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z))
  obtain ⟨q, hq, rfl⟩ := (hc z).mp hz
  rw [he, norm_two, norm_mat hg] at hh
  have ht := dist_le T' (x := Y) (y := Z) (z := -(T'.lift Y - T'.lift Z + q))
    (by simp [T'.proj_lift, hq])
  rw [euclNorm_neg] at ht
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) g.side)]

theorem wide_mem_iff (hg : g.IsLawful) (hc : T.IsCoarse g T') (M : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (Y Z : G') :
    Y ∈ wide g T' M t {Z} ↔
      T.placeDist (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z)) ≤
        t * M + 3 * g.side := by
  classical
  have hl : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hnon : 0 ≤ t * (M : ℝ) / g.side + 3 := by positivity
  rw [centres_dist hg hc, mul_comm (g.side : ℝ), ← le_div_iff₀ hl, add_div,
    mul_div_cancel_right₀ _ hl.ne']
  unfold wide
  change Y ∈ ({Z} : Finset G').biUnion (fun Z =>
    (planeBall (T'.lift Z) (t * M / g.side + 3)).image T'.proj) ↔ _
  rw [mem_biUnion]
  simp only [mem_singleton, exists_eq_left, mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hd := dist_sub_le T' z (T'.lift Z)
    rw [T'.proj_lift] at hd
    exact hd.trans (mem_filter.mp hz).2
  · intro h
    obtain ⟨z, hz, he⟩ := exists_shortest T' Y Z
    refine ⟨T'.lift Z - z, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_Icc]
      constructor <;> intro i
      all_goals
        have hi := (coord_abs_le z i).trans (he.trans_le h)
        have hh := abs_le.mp (hi.trans (Nat.le_ceil _))
        simp only [Pi.sub_apply]
        first
        | exact_mod_cast (show (T'.lift Z i : ℝ) - (⌈t * (M : ℝ) / g.side + 3⌉₊ : ℕ) ≤
            (T'.lift Z i : ℝ) - z i by linarith [hh.2])
        | exact_mod_cast (show (T'.lift Z i : ℝ) - z i ≤
            (T'.lift Z i : ℝ) + (⌈t * (M : ℝ) / g.side + 3⌉₊ : ℕ) by linarith [hh.1])
    · rw [sub_sub_cancel_left, euclNorm_neg, he]
      exact h
    · rw [map_sub, T'.proj_lift, hz]
      abel

section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable (X : StepOn 𝕜 n G G') (s : StepState n G G')

def markBlock : Mark G G' → G' :=
  Sum.elim (fun e => X.T.blockOf X.g X.T' e.1) (Sum.elim id Prod.fst)

theorem mark_block_mem (k : Mark G G') :
    markBlock X k ∈ X.place (StepOn.markLabel k) := by
  classical
  rcases k with e | Y | f <;> simp [markBlock, StepOn.markLabel, StepOn.place]

theorem mark_block_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (k : Mark G G') :
    X.T.placeDist (X.g.blockPlace (X.T'.lift (markBlock X k)))
      (markPlace X.g X.T X.T' k) ≤ 2 * X.g.side := by
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  rcases k with e | Y | f
  · change X.T.placeDist (X.g.blockPlace (X.T'.lift (X.T.blockOf X.g X.T' e.1)))
      (X.T.bondPlace e) ≤ _
    refine (place_triangle X.T _ (X.T.sitePlace e.1) _).trans ?_
    have h₁ := site_parent_bound hg hc e.1
    have h₂ := bond_base_bound X.T e
    rw [place_symm X.T (X.T.sitePlace e.1)] at h₁
    rw [place_symm X.T (X.T.bondPlace e)] at h₂
    linarith
  · change X.T.placeDist (X.g.blockPlace (X.T'.lift Y)) (X.g.blockPlace (X.T'.lift Y)) ≤ _
    refine (place_bound_zero X.T _ _).trans ?_
    simp [euclNorm]
  · change X.T.placeDist (X.g.blockPlace (X.T'.lift f.1))
      (X.g.coarsePlace (X.T'.lift f.1, f.2)) ≤ _
    rw [place_symm]
    linarith [coarse_base_bound (T := X.T) (T' := X.T') hg f]

theorem near_mono {t t' : ℝ} (h : t ≤ t') {a : Lattice} :
    X.Near s.m t a → X.Near s.m t' a := by
  rintro ⟨k, hk, hd⟩
  exact ⟨k, hk, hd.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))⟩

theorem mark_near (k : Mark G G') (hk : k ∈ s.m) (t : ℝ) (ht : 0 ≤ t) :
    X.Near s.m t (markPlace X.g X.T X.T' k) := by
  refine ⟨k, hk, (place_bound_zero X.T _ _).trans ?_⟩
  simp [euclNorm]
  positivity

theorem block_in_support (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (_hM : (X.g.side : ℝ) ≤ X.M) {k : Mark G G'} {Y : G'}
    (h : X.T.placeDist (X.g.blockPlace (X.T'.lift Y)) (markPlace X.g X.T X.T' k) ≤
      40 * X.M) :
    Y ∈ X.supp (StepOn.markLabel k) := by
  classical
  have hw : Y ∈ wide X.g X.T' X.M 50 {markBlock X k} := by
    apply (wide_mem_iff hg hc X.M 50 (by norm_num) _ _).mpr
    have h₁ := place_triangle X.T (X.g.blockPlace (X.T'.lift Y))
      (markPlace X.g X.T X.T' k) (X.g.blockPlace (X.T'.lift (markBlock X k)))
    rw [place_symm X.T (markPlace X.g X.T X.T' k)] at h₁
    linarith [mark_block_bound X hg hc k]
  have hr : (StepOn.markLabel k).IsMark := by
    rcases k with _ | _ | _ <;> trivial
  unfold StepOn.supp
  rw [ite_eq_left hr]
  unfold wide at hw ⊢
  obtain ⟨Z, hZ, h⟩ := mem_biUnion.mp hw
  rw [mem_singleton.mp hZ] at h
  exact mem_biUnion.mpr ⟨_, mark_block_mem X k, h⟩

theorem block_near_mem (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (hp : X.IsPlaced s) {Y : G'}
    (h : X.Near s.m 40 (X.g.blockPlace (X.T'.lift Y))) : Y ∈ s.B := by
  obtain ⟨k, hk, hd⟩ := h
  exact hp k hk (block_in_support X hg hc hM hd)

theorem site_in_region (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {x : G} (hY : X.T.blockOf X.g X.T' x ∈ s.B) : x ∈ X.sites s.B := by
  classical
  obtain ⟨⟨Y, j⟩, hj⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
  rw [ObsEnergy.blockSiteEquiv_apply] at hj
  have hb := LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y j.property
  have hY' : Y ∈ s.B := by simpa only [← hj, hb] using hY
  exact mem_biUnion.mpr ⟨Y, hY', mem_image.mpr ⟨j, j.property, hj⟩⟩

end

end SigmaModel.MarkedValue


