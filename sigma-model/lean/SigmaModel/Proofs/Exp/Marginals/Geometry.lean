module

public import SigmaModel.Statements.Exp.Local
public import SigmaModel.Proofs.Obs.TorusStep.Grid
public import SigmaModel.Proofs.Obs.Grid.IndexSpread
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
public import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-!
# Regional marginal geometry
RegionMarginals, L1471 and L1501–L1505: retain the mark buffers and the affine stencil.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.ExpMarginals

open ObsTorus

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- A bound on the distance of two doubled places with a representative of the period. -/
def Close (T : Periods G) (a b : Lattice) (r : ℝ) : Prop :=
  ∃ z, T.proj z = 0 ∧ euclNorm (a - b + 2 • z) / 2 ≤ r

private theorem norm_double (z : Lattice) : euclNorm (2 • z) = 2 * euclNorm z := by
  unfold euclNorm
  simp only [two_nsmul, Pi.add_apply, Int.cast_add]
  rw [show ∀ x y : ℝ, (x+x)^2 + (y+y)^2 = 4 * (x^2+y^2) by intros; ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem Close.mono {T : Periods G} {a b : Lattice} {r s : ℝ}
    (h : Close T a b r) (hrs : r ≤ s) : Close T a b s := by
  obtain ⟨z, hz, hb⟩ := h
  exact ⟨z, hz, hb.trans hrs⟩

theorem Close.symm {T : Periods G} {a b : Lattice} {r : ℝ}
    (h : Close T a b r) : Close T b a r := by
  obtain ⟨z, hz, hb⟩ := h
  refine ⟨-z, by simp [hz], ?_⟩
  rw [show b-a+2 • -z = -(a-b+2 • z) by simp only [two_nsmul]; abel,
    euclNorm_neg]
  exact hb

theorem Close.trans {T : Periods G} {a b c : Lattice} {r s : ℝ}
    (h : Close T a b r) (h' : Close T b c s) : Close T a c (r+s) := by
  obtain ⟨z, hz, hb⟩ := h
  obtain ⟨w, hw, hc⟩ := h'
  refine ⟨z+w, by simp [hz, hw], ?_⟩
  rw [show a-c+2 • (z+w) = (a-b+2 • z)+(b-c+2 • w) by
    rw [nsmul_add]; abel]
  linarith [euclNorm_add_le (a-b+2 • z) (b-c+2 • w)]

theorem Close.shift {T : Periods G} {a b p q : Lattice} {r : ℝ}
    (h : Close T a b r) (hp : T.proj p = 0) (hq : T.proj q = 0) :
    Close T (a+2 • p) (b+2 • q) r := by
  obtain ⟨z, hz, hb⟩ := h
  refine ⟨z+q-p, by simp [hz, hp, hq], ?_⟩
  convert hb using 2
  simp only [nsmul_sub, nsmul_add]
  abel

theorem Close.plane {T : Periods G} {a b : Lattice} {r : ℝ}
    (h : placeDist a b ≤ r) : Close T a b r :=
  ⟨0, map_zero _, by simpa [placeDist] using h⟩

private theorem norm_sq_nat (z : Lattice) :
    euclNorm z = √(((z 0).natAbs^2 + (z 1).natAbs^2 : ℕ) : ℝ) := by
  simp [euclNorm, Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem Close.of_le {T : Periods G} {a b : Lattice} {r : ℝ}
    (h : T.placeDist a b ≤ r) : Close T a b r := by
  classical
  let I := {z : Lattice // T.proj z = 0}
  let _ : Nonempty I := ⟨⟨0, map_zero _⟩⟩
  let f (z : I) := ((a-b+2 • z.val) 0).natAbs^2 + ((a-b+2 • z.val) 1).natAbs^2
  have hex : ∃ n, ∃ z : I, f z = n := ⟨_, ⟨0, map_zero _⟩, rfl⟩
  obtain ⟨z, hz⟩ := Nat.find_spec hex
  refine ⟨z, z.property, le_trans ?_ h⟩
  apply le_ciInf
  intro w
  rw [norm_sq_nat, norm_sq_nat]
  have hw := Nat.find_min' hex ⟨w, rfl⟩
  rw [← hz] at hw
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hw)) two_pos.le

theorem site_close (T : Periods G) {x y : G} {r : ℝ}
    (h : T.dist x y ≤ r) : Close T (T.sitePlace x) (T.sitePlace y) r := by
  obtain ⟨z, hz, hzn⟩ := exists_shortest T x y
  refine ⟨T.lift y - T.lift x - z, by simp [T.proj_lift, hz], ?_⟩
  rw [show T.sitePlace x - T.sitePlace y + 2 • (T.lift y - T.lift x - z) =
      2 • -z by simp only [Periods.sitePlace, two_nsmul]; abel,
    norm_double, euclNorm_neg, hzn]
  linarith

variable {g : StepGrid} {T : Periods G} {T' : Periods G'}

private theorem edge_eq (x : Lattice) (i : Fin 2) :
    edgePlace (x,i) = 2 • x + unitStep i := by
  ext j
  simp [edgePlace, two_mul]

private theorem block_add (Y z : Lattice) :
    g.blockPlace (Y+z) = g.blockPlace Y + 2 • (g.mat *ᵥ z) := by
  ext i
  simp [StepGrid.blockPlace, Matrix.mulVec_add]
  ring

private theorem coarse_eq (Y : Lattice) (i : Fin 2) :
    g.coarsePlace (Y,i) = g.blockPlace Y + g.mat *ᵥ unitStep i := by
  unfold StepGrid.coarsePlace
  rw [edge_eq, two_nsmul, Matrix.mulVec_add, Matrix.mulVec_add]
  ext j
  simp [StepGrid.blockPlace]
  ring

private theorem site_lift_close {a z : Lattice} {r : ℝ} (h : Close T a (2 • z) r) :
    Close T a (T.sitePlace (T.proj z)) r := by
  let p := T.lift (T.proj z)-z
  have hp : T.proj p = 0 := by simp [p, T.proj_lift]
  have he : T.sitePlace (T.proj z) = 2 • z + 2 • p := by
    rw [← nsmul_add]
    dsimp [p, Periods.sitePlace]
    abel
  rw [he]
  simpa using h.shift (p := 0) (map_zero _) hp

private theorem bond_lift_close {a z : Lattice} {i : Fin 2} {r : ℝ}
    (h : Close T a (edgePlace (z,i)) r) :
    Close T a (T.bondPlace (T.proj z,i)) r := by
  let p := T.lift (T.proj z)-z
  have hp : T.proj p = 0 := by simp [p, T.proj_lift]
  have he : T.bondPlace (T.proj z,i) = edgePlace (z,i) + 2 • p := by
    rw [Periods.bondPlace, edge_eq, edge_eq]
    simp only [p, two_nsmul]
    abel
  rw [he]
  simpa using h.shift (p := 0) (map_zero _) hp

private theorem block_lift_close (hc : T.IsCoarse g T') {a Y : Lattice} {r : ℝ}
    (h : Close T a (g.blockPlace Y) r) :
    Close T a (g.blockPlace (T'.lift (T'.proj Y))) r := by
  let z := T'.lift (T'.proj Y)-Y
  have hz : T'.proj z = 0 := by simp [z, T'.proj_lift]
  have hp := (hc _).mpr ⟨z, hz, rfl⟩
  have he : T'.lift (T'.proj Y) = Y+z := by dsimp [z]; abel
  rw [he, block_add]
  simpa using h.shift (p := 0) (map_zero _) hp

private theorem coarse_lift_close (hc : T.IsCoarse g T') {a Y : Lattice}
    {i : Fin 2} {r : ℝ} (h : Close T a (g.coarsePlace (Y,i)) r) :
    Close T a (g.coarsePlace (T'.lift (T'.proj Y),i)) r := by
  let z := T'.lift (T'.proj Y)-Y
  have hz : T'.proj z = 0 := by simp [z, T'.proj_lift]
  have hp := (hc _).mpr ⟨z, hz, rfl⟩
  have he : T'.lift (T'.proj Y) = Y+z := by dsimp [z]; abel
  rw [he, coarse_eq, block_add, add_right_comm, ← coarse_eq]
  simpa using h.shift (p := 0) (map_zero _) hp

theorem fine_base (T : Periods G) (e : EdgeOf G) :
    Close T (T.bondPlace e) (T.sitePlace e.1) 1 := by
  apply Close.plane
  rw [placeDist, Periods.bondPlace, edge_eq, Periods.sitePlace, add_sub_cancel_left,
    ObsEnergy.unit_length]
  norm_num

theorem fine_tip (T : Periods G) (e : EdgeOf G) :
    Close T (T.bondPlace e) (T.sitePlace (T.tip e)) 1 := by
  let z := T.lift e.1 + unitStep e.2
  have hz : T.proj z = T.tip e := by simp [z, Periods.tip, Periods.step, T.proj_lift]
  rw [← hz]
  apply site_lift_close
  apply Close.plane
  rw [placeDist, Periods.bondPlace, edge_eq]
  rw [show 2 • T.lift e.1 + unitStep e.2 - 2 • z = -unitStep e.2 by
    dsimp [z]; simp only [two_nsmul, nsmul_add]; abel, euclNorm_neg, ObsEnergy.unit_length]
  norm_num

theorem coarse_base (hg : g.IsLawful) (e : EdgeOf G') :
    Close T (g.coarsePlace (T'.lift e.1,e.2)) (g.blockPlace (T'.lift e.1)) g.side := by
  apply Close.plane
  rw [placeDist, coarse_eq, add_sub_cancel_left, norm_mat hg, ObsEnergy.unit_length,
    mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) g.side]

theorem coarse_tip (hg : g.IsLawful) (hc : T.IsCoarse g T') (e : EdgeOf G') :
    Close T (g.coarsePlace (T'.lift e.1,e.2)) (g.blockPlace (T'.lift (T'.tip e))) g.side := by
  let Y := T'.lift e.1 + unitStep e.2
  have hY : T'.proj Y = T'.tip e := by simp [Y, Periods.tip, Periods.step, T'.proj_lift]
  rw [← hY]
  apply block_lift_close hc
  apply Close.plane
  dsimp only [Y]
  rw [placeDist, coarse_eq, block_add, add_sub_add_left_eq_sub]
  rw [show g.mat *ᵥ unitStep e.2 - 2 • (g.mat *ᵥ unitStep e.2) =
    -(g.mat *ᵥ unitStep e.2) by simp only [two_nsmul]; abel,
    euclNorm_neg, norm_mat hg, ObsEnergy.unit_length, mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) g.side]

private theorem norm_centre (x Y : Lattice) :
    euclNorm (2 • x - g.blockPlace Y) = 2 * g.centreDist x Y := by
  have he (i : Fin 2) : ((2 • x - g.blockPlace Y) i : ℝ) =
      2 * ((x i : ℝ) - g.centre Y i) := by
    simp [StepGrid.centre, StepGrid.blockPlace]
    ring
  unfold euclNorm StepGrid.centreDist
  rw [he 0, he 1, show ∀ a b : ℝ, (2*a)^2 + (2*b)^2 = 4*(a^2+b^2) by
    intros; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem site_parent (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : G) :
    Close T (T.sitePlace x) (g.blockPlace (T'.lift (T.blockOf g T' x))) g.side := by
  apply block_lift_close hc
  apply Close.plane
  rw [placeDist, Periods.sitePlace, norm_centre]
  linarith [(IndexSpread.proof g hg (T.lift x) (T.lift x)).2.1]

theorem centre_dist (hg : g.IsLawful) (hc : T.IsCoarse g T') {Y Z : G'} {r : ℝ}
    (h : Close T (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z)) r) :
    (g.side : ℝ) * T'.dist Y Z ≤ r := by
  obtain ⟨p,hp,hd⟩ := h
  obtain ⟨q,hq,rfl⟩ := (hc p).mp hp
  have he : g.blockPlace (T'.lift Y) - g.blockPlace (T'.lift Z) + 2 • (g.mat *ᵥ q) =
      2 • (g.mat *ᵥ (T'.lift Y - T'.lift Z + q)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, nsmul_add, nsmul_sub]
    ext i
    simp [StepGrid.blockPlace, two_mul]
  rw [he, norm_double, norm_mat hg] at hd
  have hdist := dist_le T' (x := Y) (y := Z) (z := -(T'.lift Y-T'.lift Z+q))
    (by simp [T'.proj_lift,hq])
  rw [euclNorm_neg] at hdist
  exact (mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)).trans (by linarith)

theorem mem_wide (hg : g.IsLawful) (hc : T.IsCoarse g T') {M : ℕ} {t : ℝ}
    {Y Z : G'} {P : Finset G'} (hY : Y ∈ P)
    (h : Close T (g.blockPlace (T'.lift Y)) (g.blockPlace (T'.lift Z)) (t*M)) :
    Z ∈ wide g T' M t P := by
  classical
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hd := centre_dist hg hc h
  obtain ⟨z,hz,hn⟩ := exists_shortest T' Y Z
  have hb : euclNorm z ≤ t*M/g.side + 3 := by
    rw [hn]
    have hdiv : T'.dist Y Z ≤ t*M/g.side := (le_div_iff₀ hs).mpr (by rwa [mul_comm])
    linarith
  refine Finset.mem_biUnion.mpr ⟨Y,hY,Finset.mem_image.mpr
    ⟨T'.lift Y + z, ?_, by rw [map_add,T'.proj_lift,hz]; abel⟩⟩
  refine Finset.mem_filter.mpr ⟨?_, by simpa using hb⟩
  rw [Finset.mem_Icc]
  constructor <;> intro i
  all_goals
    have hi := (coord_abs_le z i).trans (hb.trans (Nat.le_ceil _))
    rw [abs_le] at hi
    simp only [Pi.add_apply]
    first
    | exact_mod_cast (show (T'.lift Y i : ℝ) - ⌈t*M/g.side+3⌉₊ ≤
        (T'.lift Y i : ℝ) + z i by linarith [hi.1])
    | exact_mod_cast (show (T'.lift Y i : ℝ) + z i ≤
        (T'.lift Y i : ℝ) + ⌈t*M/g.side+3⌉₊ by linarith [hi.2])

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The row's doubled position. -/
def rowPos (h : RowOf G ⊕ G') : Lattice :=
  rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)

/-- The coarse bond's doubled position. -/
def coarsePos (e : EdgeOf G') : Lattice :=
  X.g.coarsePlace (X.T'.lift e.1,e.2)

theorem root_close {e f : EdgeOf G} (h : X.ker.root e f ≠ 0) :
    Close X.T (X.T.bondPlace e) (X.T.bondPlace f) (cutRange X.M) := by
  classical
  obtain ⟨⟨z,i⟩, hz, hk⟩ := ObsEnergy.foldKernel_ne_zero h
  change (X.T.proj z,i) = f at hz
  have hd : placeDist (X.T.bondPlace e) (edgePlace (z,i)) ≤ cutRange X.M := by
    by_contra hn
    exact hk (ite_eq_right hn)
  rw [← hz]
  exact bond_lift_close (Close.plane hd)

theorem root'_close (hc : X.T.IsCoarse X.g X.T') {e f : EdgeOf G'}
    (h : X.ker.root' e f ≠ 0) :
    Close X.T (coarsePos X e) (coarsePos X f) (cutRange X.M) := by
  classical
  obtain ⟨⟨z,i⟩,hz,hk⟩ := ObsEnergy.foldKernel_ne_zero h
  change (X.T'.proj z,i) = f at hz
  have hd : placeDist (coarsePos X e) (X.g.coarsePlace (z,i)) ≤ cutRange X.M := by
    by_contra hn
    exact hk (ite_eq_right hn)
  rw [← hz]
  exact coarse_lift_close hc (Close.plane hd)

theorem isoM_close (hc : X.T.IsCoarse X.g X.T') {h : RowOf G ⊕ G'} {r : RowOf G'}
    (hn : X.ker.isoM h r ≠ 0) :
    Close X.T (rowPos X h) (coarsePos X r.2) (cutRange X.M) := by
  classical
  obtain ⟨⟨j,z,i⟩,hz,hk⟩ := ObsEnergy.foldKernel_ne_zero hn
  change (j,X.T'.proj z,i) = r at hz
  have hd : placeDist (rowPos X h) (X.g.coarsePlace (z,i)) ≤ cutRange X.M := by
    cases h <;> by_contra hn <;> exact hk (ite_eq_right hn)
  rw [← hz]
  exact coarse_lift_close hc (Close.plane hd)

theorem row_close (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) {h : RowOf G ⊕ G'} {x : G} (hn : X.rowK h x ≠ 0) :
    Close X.T (rowPos X h) (X.T.sitePlace x) (cutRange X.M + (X.g.side : ℝ) + 1) := by
  classical
  have hs : (0 : ℝ) ≤ cutRange X.M := Nat.cast_nonneg _
  have hl : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  cases h with
  | inl r =>
    have grad {e : EdgeOf G} (he : gradKer X.T.step e x ≠ 0) :
        Close X.T (X.T.bondPlace e) (X.T.sitePlace x) 1 := by
      rcases ObsEnergy.gradKer_ne_zero he with rfl | rfl
      · exact fine_base X.T e
      · exact fine_tip X.T e
    change rowKer X.T.step X.S.c₀ X.ker.root r x ≠ 0 at hn
    unfold rowKer at hn
    split_ifs at hn
    · exact (grad (right_ne_zero_of_mul hn)).mono (by linarith)
    · have he : ∃ f, X.ker.root r.2 f * gradKer X.T.step f x ≠ 0 := by
        by_contra! hz
        exact hn ((tsum_congr hz).trans tsum_zero)
      obtain ⟨f,hf⟩ := he
      exact ((root_close X (left_ne_zero_of_mul hf)).trans
        (grad (right_ne_zero_of_mul hf))).mono (by linarith)
  | inr Y =>
    have hne : foldKernel X.T'.lift X.T.proj X.g.avg Y x ≠ 0 := by
      intro hz
      apply hn
      have he : X.ker.avg = foldKernel X.T'.lift X.T.proj X.O.avg := rfl
      simp [StepOn.rowK,he,ha,hz]
    let e := ObsEnergy.blockSiteEquiv hg hc
    obtain ⟨⟨Z,k⟩,rfl⟩ := e.surjective x
    rw [ObsEnergy.avg_at_site hg hc] at hne
    have hZY : Z = Y := by
      by_contra h
      exact hne (ite_eq_right h)
    subst Z
    have hx : X.T.blockOf X.g X.T' (e (Y,k)) = Y := by
      change X.T.blockOf X.g X.T' (ObsEnergy.blockSiteEquiv hg hc (Y,k)) = Y
      rw [ObsEnergy.blockSiteEquiv_apply]
      exact LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y k.property
    have h := site_parent hg hc (e (Y,k))
    rw [hx] at h
    exact h.symm.mono (by linarith)

theorem sites_mem (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (x : G) :
    x ∈ X.sites B ↔ X.T.blockOf X.g X.T' x ∈ B := by
  classical
  change x ∈ B.biUnion (fun Y => X.g.block.image (X.T.siteOf X.g X.T' Y)) ↔ _
  constructor
  · intro h
    obtain ⟨Y,hY,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    rwa [LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y hk]
  · intro hx
    obtain ⟨⟨Y,k⟩,rfl⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
    rw [ObsEnergy.blockSiteEquiv_apply] at hx ⊢
    rw [LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y k.property] at hx
    exact Finset.mem_biUnion.mpr ⟨Y,hx,Finset.mem_image.mpr ⟨k,k.property,rfl⟩⟩

theorem mark_centre {C : Finset (StepLabel G G')} {m : Mark G G'}
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hm : m ∈ StepOn.patternOf C) :
    ∃ l ∈ C, l.IsMark ∧ ∃ Y ∈ X.place l,
      Close X.T (markPlace X.g X.T X.T' m) (X.g.blockPlace (X.T'.lift Y))
        (X.g.side + 1 : ℝ) := by
  classical
  obtain ⟨l,hl,hml⟩ := Finset.mem_biUnion.mp hm
  cases l with
  | fineMark e b =>
    have he : m = Sum.inl e := Finset.mem_singleton.mp hml
    subst m
    refine ⟨_,hl,trivial,X.T.blockOf X.g X.T' e.1,by simp [StepOn.place],?_⟩
    exact ((fine_base X.T e).trans (site_parent hg hc e.1)).mono (by linarith)
  | blockMark Y =>
    have he : m = Sum.inr (Sum.inl Y) := Finset.mem_singleton.mp hml
    subst m
    refine ⟨_,hl,trivial,Y,by simp [StepOn.place],?_⟩
    exact ⟨0,map_zero _,by simp [markPlace,euclNorm]; positivity⟩
  | outMark e =>
    have he : m = Sum.inr (Sum.inr e) := Finset.mem_singleton.mp hml
    subst m
    refine ⟨_,hl,trivial,e.1,by simp [StepOn.place],?_⟩
    exact (coarse_base (T := X.T) hg e).mono (by linarith)
  | old P J => simp [StepLabel.marks] at hml
  | prof a => simp [StepLabel.marks] at hml
  | chart o => simp [StepLabel.marks] at hml
  | term k o P r => simp [StepLabel.marks] at hml

end SigmaModel.ExpMarginals
