module

public import SigmaModel.Defs.Exp.Place
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Loc.SiteSums.Geometry

/-!
Distances of doubled places on the torus (L1206–L1208, L1237–L1247, L1471).
Use these lemmas to pass between period witnesses and place distances, to project
lattice sites and bonds, and to estimate balls and block centres.
The proofs adapt CentreChords.Place and ExpLocalTerms.Geometry in this repository,
including the existing LocSiteSums.graphBall_card for graph balls.
-/

public section

open scoped Matrix Classical

namespace SigmaModel.Tools

open ObsTorus

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Any period representative bounds the place distance. -/
theorem place_le (T : Periods G) (a b p : Lattice) (hp : T.proj p = 0) :
    T.placeDist a b ≤ euclNorm (a - b + 2 • p) / 2 := by
  unfold Periods.placeDist
  refine ciInf_le (f := fun z : {z : Lattice // T.proj z = 0} =>
    euclNorm (a - b + 2 • (z : Lattice)) / 2) ?_ ⟨p, hp⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact div_nonneg (euclNorm_nonneg _) (by norm_num)

private def normSq (z : Lattice) : ℕ := (z 0).natAbs ^ 2 + (z 1).natAbs ^ 2

private theorem eucl_eq_sqrt (z : Lattice) : euclNorm z = √(normSq z : ℝ) := by
  simp [euclNorm, normSq, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- The minimum in the place distance is attained. -/
theorem place_attained (T : Periods G) (a b : Lattice) :
    ∃ z, T.proj z = 0 ∧ euclNorm (a - b + 2 • z) / 2 = T.placeDist a b := by
  classical
  let I := {z : Lattice // T.proj z = 0}
  let zero : I := ⟨0, map_zero _⟩
  have : Nonempty I := ⟨zero⟩
  have hex : ∃ m, ∃ z : I, normSq (a - b + 2 • (z : Lattice)) = m := ⟨_, zero, rfl⟩
  obtain ⟨z, hz⟩ := Nat.find_spec hex
  refine ⟨z, z.property, le_antisymm ?_ (place_le T a b z z.property)⟩
  change _ ≤ ⨅ w : I, euclNorm (a - b + 2 • (w : Lattice)) / 2
  apply le_ciInf
  intro w
  rw [eucl_eq_sqrt, eucl_eq_sqrt]
  have hw := Nat.find_min' hex ⟨w, rfl⟩
  rw [← hz] at hw
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hw)) (by norm_num)

/-- A place distance bound is equivalent to a period witness with that bound. -/
theorem placeDist_le_iff (T : Periods G) {a b : Lattice} {r : ℝ} :
    T.placeDist a b ≤ r ↔ ∃ p, T.proj p = 0 ∧ euclNorm (a - b + 2 • p) / 2 ≤ r := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := place_attained T a b
    exact ⟨p, hp, he.trans_le h⟩
  · rintro ⟨p, hp, h⟩
    exact (place_le T a b p hp).trans h

/-- The place distance satisfies the triangle inequality. -/
theorem placeDist_triangle (T : Periods G) (a b c : Lattice) :
    T.placeDist a c ≤ T.placeDist a b + T.placeDist b c := by
  obtain ⟨p, hp, ep⟩ := place_attained T a b
  obtain ⟨q, hq, eq⟩ := place_attained T b c
  refine (place_le T a c (p + q) (by simp [hp, hq])).trans ?_
  rw [← ep, ← eq, show a - c + 2 • (p + q) =
    (a - b + 2 • p) + (b - c + 2 • q) by abel]
  linarith [euclNorm_add_le (a - b + 2 • p) (b - c + 2 • q)]

/-- The place distance is symmetric. -/
theorem placeDist_symm (T : Periods G) (a b : Lattice) :
    T.placeDist a b = T.placeDist b a := by
  suffices h : ∀ a b, T.placeDist a b ≤ T.placeDist b a from le_antisymm (h a b) (h b a)
  intro u v
  obtain ⟨p, hp, ep⟩ := place_attained T v u
  have hl := place_le T u v (-p) (by simp [hp])
  rwa [show u - v + 2 • (-p) = -(v - u + 2 • p) by abel, euclNorm_neg, ep] at hl

/-- Adding twice a period to either place preserves distance. -/
theorem place_shift (T : Periods G) (a b p q : Lattice) (hp : T.proj p = 0)
    (hq : T.proj q = 0) : T.placeDist (a + 2 • p) (b + 2 • q) = T.placeDist a b := by
  obtain ⟨u, hu, eu⟩ := place_attained T a b
  obtain ⟨v, hv, ev⟩ := place_attained T (a + 2 • p) (b + 2 • q)
  apply le_antisymm
  · have h := place_le T (a + 2 • p) (b + 2 • q) (u + q - p) (by simp [hu, hp, hq])
    rwa [show a + 2 • p - (b + 2 • q) + 2 • (u + q - p) = a - b + 2 • u by abel, eu] at h
  · have h := place_le T a b (v + p - q) (by simp [hv, hp, hq])
    rwa [show a - b + 2 • (v + p - q) = a + 2 • p - (b + 2 • q) + 2 • v by abel, ev] at h

/-- Doubling a lattice vector doubles its Euclidean norm. -/
theorem eucl_two (a : Lattice) : euclNorm (2 • a) = 2 * euclNorm a := by
  unfold euclNorm
  simp only [two_nsmul, Pi.add_apply, Int.cast_add]
  rw [show ∀ x y : ℝ, (x + x) ^ 2 + (y + y) ^ 2 = 4 * (x ^ 2 + y ^ 2) from by
    intros; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]

/-- Site places recover the torus site distance. -/
theorem site_place_dist (T : Periods G) (x y : G) :
    T.placeDist (T.sitePlace x) (T.sitePlace y) = T.dist x y := by
  obtain ⟨p, hp, ep⟩ := place_attained T (T.sitePlace x) (T.sitePlace y)
  obtain ⟨d, hd, ed⟩ := exists_shortest T x y
  have hx : T.sitePlace x - T.sitePlace y + 2 • p = 2 • (T.lift x - T.lift y + p) := by
    unfold Periods.sitePlace
    abel
  apply le_antisymm
  · have h := place_le T (T.sitePlace x) (T.sitePlace y) (T.lift y - T.lift x - d)
      (by simp [T.proj_lift, hd])
    rw [show T.sitePlace x - T.sitePlace y + 2 • (T.lift y - T.lift x - d) = 2 • (-d) by
      unfold Periods.sitePlace
      abel, eucl_two, euclNorm_neg, ed] at h
    linarith
  · rw [hx, eucl_two] at ep
    have h := dist_le T (x := x) (y := y) (z := -(T.lift x - T.lift y + p)) (by
      simp [hp, T.proj_lift])
    rw [euclNorm_neg] at h
    linarith

/-- The plane distance bounds the torus place distance. -/
theorem place_le_zero (T : Periods G) (a b : Lattice) :
    T.placeDist a b ≤ euclNorm (a - b) / 2 := by simpa using place_le T a b 0 (map_zero _)

/-- Projecting a site preserves its place distances. -/
theorem site_place_project (T : Periods G) (x b : Lattice) :
    T.placeDist (T.sitePlace (T.proj x)) b = T.placeDist (2 • x) b := by
  let p := T.lift (T.proj x) - x
  have hp : T.proj p = 0 := by simp [p, T.proj_lift]
  have hx : T.sitePlace (T.proj x) = 2 • x + 2 • p := by
    unfold Periods.sitePlace
    dsimp [p]
    abel
  have h := place_shift T (2 • x) b p 0 hp (map_zero T.proj)
  rw [← hx, nsmul_zero, add_zero] at h
  exact h

/-- A bond place is twice its base plus a unit step. -/
theorem edge_place_eq (e : EdgeOf Lattice) : edgePlace e = 2 • e.1 + unitStep e.2 := by
  ext i
  simp [edgePlace, two_mul]

/-- Projecting a bond preserves its place distances. -/
theorem bond_place_project (T : Periods G) (x : Lattice) (i : Fin 2) (b : Lattice) :
    T.placeDist (T.bondPlace (T.proj x, i)) b = T.placeDist (edgePlace (x, i)) b := by
  let p := T.lift (T.proj x) - x
  have hp : T.proj p = 0 := by simp [p, T.proj_lift]
  have hx : T.bondPlace (T.proj x, i) = edgePlace (x, i) + 2 • p := by
    simp only [Periods.bondPlace, edge_place_eq]
    dsimp [p]
    abel
  simpa only [← hx, nsmul_zero, add_zero] using place_shift T (edgePlace (x, i)) b p 0 hp
    (map_zero _)

/-- A block place is the translated doubled grid image. -/
theorem block_place_eq (g : StepGrid) (Y : Lattice) :
    g.blockPlace Y = g.twiceCentre + 2 • (g.mat *ᵥ Y) := by
  ext i
  simp [StepGrid.blockPlace, two_mul]

/-- Projecting a block preserves its place distances. -/
theorem block_place_project {g : StepGrid} {T : Periods G} {T' : Periods G'}
    (hc : T.IsCoarse g T') (Y b : Lattice) :
    T.placeDist (g.blockPlace (T'.lift (T'.proj Y))) b = T.placeDist (g.blockPlace Y) b := by
  let p := T'.lift (T'.proj Y) - Y
  have hp : T'.proj p = 0 := by simp [p, T'.proj_lift]
  have h : T.proj (g.mat *ᵥ p) = 0 := (hc _).mpr ⟨p, hp, rfl⟩
  have hx : g.blockPlace (T'.lift (T'.proj Y)) = g.blockPlace Y + 2 • (g.mat *ᵥ p) := by
    rw [block_place_eq, block_place_eq, show T'.lift (T'.proj Y) = Y + p by dsimp [p]; abel,
      Matrix.mulVec_add]
    abel
  simpa only [← hx, nsmul_zero, add_zero] using place_shift T (g.blockPlace Y) b
    (g.mat *ᵥ p) 0 h (map_zero _)

/-- Projecting a coarse bond preserves its place distances. -/
theorem coarse_place_project {g : StepGrid} {T : Periods G} {T' : Periods G'}
    (hc : T.IsCoarse g T') (Y b : Lattice) (i : Fin 2) :
    T.placeDist (g.coarsePlace (T'.lift (T'.proj Y), i)) b =
      T.placeDist (g.coarsePlace (Y, i)) b := by
  let p := T'.lift (T'.proj Y) - Y
  have hp : T'.proj p = 0 := by simp [p, T'.proj_lift]
  have h : T.proj (g.mat *ᵥ p) = 0 := (hc _).mpr ⟨p, hp, rfl⟩
  have hx : g.coarsePlace (T'.lift (T'.proj Y), i) =
      g.coarsePlace (Y, i) + 2 • (g.mat *ᵥ p) := by
    unfold StepGrid.coarsePlace
    rw [edge_place_eq, edge_place_eq]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [show T'.lift (T'.proj Y) = Y + p by dsimp [p]; abel, Matrix.mulVec_add]
    funext j
    simp only [two_nsmul, Pi.add_apply]
    abel
  simpa only [← hx, nsmul_zero, add_zero] using place_shift T (g.coarsePlace (Y, i)) b
    (g.mat *ᵥ p) 0 h (map_zero _)

/-- The doubled centre displacement has twice the centre distance. -/
theorem centre_distance (g : StepGrid) (x Y : Lattice) :
    euclNorm (2 • x - g.blockPlace Y) = 2 * g.centreDist x Y := by
  have hc (i : Fin 2) : (((2 • x - g.blockPlace Y : Lattice) i : ℤ) : ℝ) =
      2 * ((x i : ℝ) - g.centre Y i) := by
    simp [StepGrid.centre, StepGrid.blockPlace, Pi.sub_apply]
    ring
  unfold euclNorm StepGrid.centreDist
  rw [hc 0, hc 1, show ∀ a b : ℝ, (2 * a) ^ 2 + (2 * b) ^ 2 = 4 * (a ^ 2 + b ^ 2)
      from fun a b => by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]

/-- A bond is within half a unit of its base. -/
theorem bond_place_near_base (T : Periods G) (e : EdgeOf G) :
    T.placeDist (T.bondPlace e) (T.sitePlace e.1) ≤ 1 / 2 := by
  refine (place_le_zero T _ _).trans ?_
  rw [Periods.bondPlace, Periods.sitePlace, edge_place_eq, add_sub_cancel_left,
    ObsEnergy.unit_length]

/-- A site is within one side length of its parent centre. -/
theorem place_near_parent {g : StepGrid} (hg : g.IsLawful) (T : Periods G) (T' : Periods G')
    (hc : T.IsCoarse g T') (x : G) :
    T.placeDist (T.sitePlace x) (g.blockPlace (T'.lift (T.blockOf g T' x))) ≤ g.side := by
  rw [Periods.blockOf, placeDist_symm, block_place_project hc, placeDist_symm]
  refine (place_le_zero T _ _).trans ?_
  rw [Periods.sitePlace, centre_distance]
  linarith [(IndexSpread.proof g hg (T.lift x) (T.lift x)).2.1]

/-- Place distances are nonnegative. -/
theorem place_nonneg (T : Periods G) (a b : Lattice) : 0 ≤ T.placeDist a b := by
  obtain ⟨z, _, hz⟩ := place_attained T a b
  rw [← hz]
  exact div_nonneg (euclNorm_nonneg _) (by norm_num)

/-- Block centre distances scale by the grid side. -/
theorem block_place_dist {g : StepGrid} (hg : g.IsLawful) (T : Periods G) (T' : Periods G')
    (hc : T.IsCoarse g T') (Y Z : G') :
    T.placeDist (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z)) =
      g.side * T'.dist Y Z := by
  obtain ⟨z, hz, he⟩ := exists_shortest T' Y Z
  obtain ⟨p, hp, hpe⟩ := place_attained T (g.blockPlace (T'.lift Y))
    (g.blockPlace (T'.lift Z))
  obtain ⟨v, hv, rfl⟩ := (hc _).mp hp
  have hform (w : Lattice) :
      g.blockPlace (T'.lift Y) - g.blockPlace (T'.lift Z) + 2 • (g.mat *ᵥ w) =
        2 • (g.mat *ᵥ (T'.lift Y - T'.lift Z + w)) := by
    rw [block_place_eq, block_place_eq, Matrix.mulVec_add, Matrix.mulVec_sub]
    abel
  apply le_antisymm
  · let w := T'.lift Z - T'.lift Y - z
    have hw : T'.proj w = 0 := by simp [w, hz, T'.proj_lift]
    have h := place_le T (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z))
      (g.mat *ᵥ w) ((hc _).mpr ⟨w, hw, rfl⟩)
    rw [hform, show T'.lift Y - T'.lift Z + w = -z by dsimp [w]; abel,
      eucl_two, norm_mat hg, euclNorm_neg, he] at h
    linarith
  · rw [hform, eucl_two, norm_mat hg] at hpe
    have h : T'.dist Y Z ≤ euclNorm (-(T'.lift Y - T'.lift Z + v)) :=
      dist_le T' (by simp [hv, T'.proj_lift])
    rw [euclNorm_neg] at h
    have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) g.side)
    linarith

/-- Membership in a plane ball is exactly a Euclidean bound. -/
theorem mem_plane_ball (x z : Lattice) (r : ℝ) :
    z ∈ planeBall x r ↔ euclNorm (z - x) ≤ r := by
  classical
  simp only [planeBall, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun hz => ⟨⟨?_, ?_⟩, hz⟩⟩
  all_goals
    intro i
    have hc := (coord_abs_le (z - x) i).trans (hz.trans (Nat.le_ceil r))
    simp only [Pi.sub_apply, Int.cast_sub] at hc
    rw [abs_le] at hc
    first
    | change x i - (⌈r⌉₊ : ℤ) ≤ z i
      exact_mod_cast (show (x i : ℝ) - ⌈r⌉₊ ≤ z i by linarith [hc.1])
    | change z i ≤ x i + (⌈r⌉₊ : ℤ)
      exact_mod_cast (show (z i : ℝ) ≤ x i + ⌈r⌉₊ by linarith [hc.2])

private theorem move_toward (c z : Lattice) (i : Fin 2) (d : ℤ)
    (hd : |z i + d - c i| < |z i - c i|) :
    euclNorm (z + (Pi.single i d : Lattice) - c) ≤ euclNorm (z - c) ∧
      stepNorm (z + (Pi.single i d : Lattice) - c) < stepNorm (z - c) := by
  have h (j : Fin 2) : |(z + (Pi.single i d : Lattice) - c) j| ≤ |(z - c) j| := by
    by_cases hj : j = i
    · subst j
      simpa using hd.le
    · simp [hj]
  have hsq (j : Fin 2) : ((z + (Pi.single i d : Lattice) - c) j : ℝ) ^ 2 ≤
      ((z - c) j : ℝ) ^ 2 := by
    exact_mod_cast sq_le_sq.mpr (h j)
  refine ⟨Real.sqrt_le_sqrt (add_le_add (hsq 0) (hsq 1)), ?_⟩
  unfold stepNorm
  have hi : ((z + (Pi.single i d : Lattice) - c) i).natAbs < ((z - c) i).natAbs := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
    simpa using hd
  have h' (j : Fin 2) : ((z + (Pi.single i d : Lattice) - c) j).natAbs ≤ ((z - c) j).natAbs := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
    exact h j
  have hx : i = 0 ∨ i = 1 := by omega
  rcases hx with rfl | rfl <;> have := h' 0 <;> have := h' 1 <;> omega

/-- The projection of a plane ball is connected. -/
theorem projected_ball_connected (T : Periods G) (c : Lattice) (r : ℝ) :
    T.Connected ((planeBall c r).image T.proj) := by
  classical
  let Q := (planeBall c r).image T.proj
  let adj : G → G → Prop := fun a b => a ∈ Q ∧ b ∈ Q ∧ T.Adj a b
  have hs : Std.Symm adj := ⟨fun _ _ ⟨ha, hb, i, hi⟩ => ⟨hb, ha, i, hi.symm⟩⟩
  have fromCentre (z : Lattice) (hz : z ∈ planeBall c r) :
      Relation.ReflTransGen adj (T.proj c) (T.proj z) := by
    generalize hn : stepNorm (z - c) = k
    induction k using Nat.strong_induction_on generalizing z with
    | h k ih =>
      by_cases he : z = c
      · rw [he]
      have hex : ∃ i, z i ≠ c i := by
        by_contra! h
        exact he (funext h)
      obtain ⟨i, hi⟩ := hex
      let d : ℤ := if z i < c i then 1 else -1
      have hd : |z i + d - c i| < |z i - c i| := by
        dsimp [d]
        split <;> rename_i ht
        · rw [abs_of_nonpos (by omega : z i + 1 - c i ≤ 0),
            abs_of_neg (by omega : z i - c i < 0)]
          omega
        · rw [abs_of_nonneg (by omega : z i + -1 - c i ≥ 0),
            abs_of_pos (by omega : z i - c i > 0)]
          omega
      let w := z + (Pi.single i d : Lattice)
      obtain ⟨hwd, hwk⟩ := move_toward c z i d hd
      have hw : w ∈ planeBall c r := (mem_plane_ball _ _ _).mpr
        (hwd.trans ((mem_plane_ball _ _ _).mp hz))
      have hp := ih (stepNorm (w - c)) (hn ▸ hwk) w hw rfl
      apply hp.tail
      refine ⟨Finset.mem_image.mpr ⟨w, hw, rfl⟩, Finset.mem_image.mpr ⟨z, hz, rfl⟩, i, ?_⟩
      have hstep : Pi.single i d = unitStep i ∨ Pi.single i d = -unitStep i := by
        dsimp [d]
        split
        · exact Or.inl rfl
        · right
          ext j
          by_cases hj : j = i <;> simp [unitStep, hj]
      change T.proj z = T.proj w + T.step i ∨ T.proj w = T.proj z + T.step i
      rcases hstep with h | h
      · right
        simp [w, h, Periods.step]
      · left
        simp [w, h, Periods.step]
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _
    ((@Relation.ReflTransGen.stdSymm _ _ hs).symm _ _ (fromCentre a ha) |>.trans
      (fromCentre b hb))

/-- A bond is within half a unit of its tip. -/
theorem fine_tip_place (T : Periods G) (e : EdgeOf G) :
    T.placeDist (T.sitePlace (T.tip e)) (T.bondPlace e) ≤ 1 / 2 := by
  have he : T.tip e = T.proj (T.lift e.1 + unitStep e.2) := by
    simp [Periods.tip, Periods.step, T.proj_lift]
  rw [he, site_place_project]
  refine (place_le_zero T _ _).trans ?_
  rw [Periods.bondPlace, edge_place_eq,
    show 2 • (T.lift e.1 + unitStep e.2) -
      (2 • T.lift e.1 + unitStep e.2) = unitStep e.2 by abel,
    ObsEnergy.unit_length]

/-- A coarse bond place is its base centre plus the grid image of a unit step. -/
theorem coarse_place_eq (g : StepGrid) (e : EdgeOf Lattice) :
    g.coarsePlace e = g.blockPlace e.1 + g.mat *ᵥ unitStep e.2 := by
  unfold StepGrid.coarsePlace
  rw [edge_place_eq, two_nsmul, Matrix.mulVec_add, Matrix.mulVec_add]
  ext i
  simp [StepGrid.blockPlace]
  ring

/-- The base centre is within half the side of a coarse bond. -/
theorem coarse_base_bound {g : StepGrid} (hg : g.IsLawful)
    (T : Periods G) (T' : Periods G') (f : EdgeOf G') :
    T.placeDist (g.coarsePlace (T'.lift f.1, f.2)) (g.blockPlace (T'.lift f.1)) ≤
      (g.side : ℝ) / 2 := by
  refine (place_le_zero T _ _).trans ?_
  rw [coarse_place_eq, add_sub_cancel_left, norm_mat hg, ObsEnergy.unit_length, mul_one]

/-- Membership of a projected plane ball is exactly a torus distance bound. -/
theorem mem_projected_ball (T : Periods G) (x y : G) (r : ℝ) :
    y ∈ (planeBall (T.lift x) r).image T.proj ↔ T.dist x y ≤ r := by
  classical
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_plane_ball] at hz
    exact (dist_le T (z := z - T.lift x) (by simp [T.proj_lift])).trans hz
  · intro h
    obtain ⟨z, hz, he⟩ := exists_shortest T x y
    refine ⟨T.lift x + z, (mem_plane_ball _ _ _).mpr ?_, ?_⟩
    · simpa [he] using h
    · rw [map_add, T.proj_lift, hz]
      abel

/-- A plane ball is bounded in size by its enclosing integer box. -/
theorem planeBall_card (c : Lattice) (r : ℝ) :
    (planeBall c r).card ≤ (2 * ⌈r⌉₊ + 1) ^ 2 := by
  unfold planeBall
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Pi.card_Icc, Fin.prod_univ_two]
  simp only [Int.card_Icc]
  have h (i : Fin 2) :
      (c i + (⌈r⌉₊ : ℤ) + 1 - (c i - ⌈r⌉₊)).toNat = 2 * ⌈r⌉₊ + 1 := by
    omega
  rw [h 0, h 1, pow_two]

/-- Projection cannot increase the cardinality of a plane ball. -/
theorem projected_ball_card (T : Periods G) (c : Lattice) (r : ℝ) :
    ((planeBall c r).image T.proj).card ≤ (2 * ⌈r⌉₊ + 1) ^ 2 :=
  Finset.card_image_le.trans (planeBall_card c r)

/-- A graph ball has at most the square of its enclosing box side in sites. -/
theorem graphBall_card (T : Periods G) [Fintype G] (x : G) (r : ℕ) :
    (Finset.univ.filter fun y => T.graphDist x y ≤ r).card ≤ (2 * r + 1) ^ 2 :=
  LocSiteSums.graphBall_card T x r

/-- A place has zero distance from itself. -/
theorem placeDist_self (T : Periods G) (a : Lattice) : T.placeDist a a = 0 := by
  apply le_antisymm _ (place_nonneg T a a)
  exact (place_le_zero T a a).trans (by simp [euclNorm])

end SigmaModel.Tools
