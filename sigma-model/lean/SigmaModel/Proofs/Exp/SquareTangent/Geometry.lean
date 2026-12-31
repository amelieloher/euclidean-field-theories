module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Proofs.Obs.TorusStep.ParentSpread
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import Mathlib.Tactic.NormNum.RealSqrt
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-!
# Locality of the graph-chart remainder (L1246–L1247, L1363–L1374)

The read sites of a selected fine row lie close to one of its endpoints.
-/

public section

namespace SigmaModel.ExpSquareTangent

open ObsTorus
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {g : StepGrid} {T : Periods G} {T' : Periods G'}

private theorem norm_two (a : Lattice) : euclNorm (2 • a) = 2 * euclNorm a := by
  unfold euclNorm
  simp only [two_nsmul, Pi.add_apply, Int.cast_add]
  rw [show ∀ x y : ℝ, (x + x) ^ 2 + (y + y) ^ 2 = 4 * (x ^ 2 + y ^ 2) by
    intros; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- A pair of doubled places can be compared using the distance of their base sites. -/
theorem placeDist_le (a b d e : Lattice) :
    T.placeDist (2 • a + d) (2 • b + e) ≤
      T.dist (T.proj a) (T.proj b) + (euclNorm d + euclNorm e) / 2 := by
  obtain ⟨z, hz, hnorm⟩ := exists_shortest T (T.proj a) (T.proj b)
  let p := b - a - z
  have hp : T.proj p = 0 := by simp [p, hz]
  refine (ciInf_le (f := fun z : {z : Lattice // T.proj z = 0} =>
    euclNorm (2 • a + d - (2 • b + e) + 2 • (z : Lattice)) / 2) ?_ ⟨p, hp⟩).trans ?_
  · exact ⟨0, by rintro _ ⟨z, rfl⟩; exact div_nonneg (euclNorm_nonneg _) (by norm_num)⟩
  · rw [show 2 • a + d - (2 • b + e) + 2 • p = -(2 • z) + d + -e by
      simp only [p, nsmul_sub]; abel]
    linarith [euclNorm_add_le (-(2 • z) + d) (-e),
      euclNorm_add_le (-(2 • z)) d, euclNorm_neg (2 • z), euclNorm_neg e, norm_two z]

private theorem centre_offset (hg : g.IsLawful) : euclNorm g.twiceCentre ≤ 2 * g.side := by
  have h := (IndexSpread.proof g hg 0 0).2.1
  rw [hg.origin] at h
  have he : euclNorm g.twiceCentre = 2 * g.centreDist 0 0 := by
    unfold euclNorm StepGrid.centreDist
    simp only [StepGrid.centre, Matrix.mulVec_zero, Pi.zero_apply, Int.cast_zero, add_zero,
      zero_sub]
    rw [show ∀ x y : ℝ, x ^ 2 + y ^ 2 = 4 * ((- (x / 2)) ^ 2 + (- (y / 2)) ^ 2) by
      intros; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  linarith

theorem base_parent_dist (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : G) :
    T.dist x (T.blockBase g T' (T.blockOf g T' x)) ≤ 2 * g.side := by
  change T.dist x (T.siteOf g T' (T'.proj (g.index (T.lift x))) 0) ≤ _
  rw [base_project hc]
  nth_rw 1 [← T.proj_lift x]
  exact (dist_sub_le T _ _).trans (by
    linarith [base_displacement hg (T.lift x) (g.index (T.lift x)),
      (IndexSpread.proof g hg (T.lift x) (T.lift x)).2.1])

theorem coarse_dist_le (hg : g.IsLawful) (hc : T.IsCoarse g T') (Y Z : G') :
    (g.side : ℝ) * T'.dist Y Z ≤ T.dist (T.blockBase g T' Y) (T.blockBase g T' Z) := by
  obtain ⟨a, ha, hnorm⟩ := exists_shortest T (T.blockBase g T' Y) (T.blockBase g T' Z)
  change T.proj a = T.proj (g.mat *ᵥ T'.lift Z + 0) -
    T.proj (g.mat *ᵥ T'.lift Y + 0) at ha
  simp only [add_zero] at ha
  have hp : T.proj (a - g.mat *ᵥ (T'.lift Z - T'.lift Y)) = 0 := by
    rw [map_sub, Matrix.mulVec_sub, map_sub, ha, sub_self]
  obtain ⟨p, hp, he⟩ := (hc _).mp hp
  have hrep : a = g.mat *ᵥ (T'.lift Z - T'.lift Y + p) := by
    rw [Matrix.mulVec_add]
    rw [← he]
    abel
  rw [← hnorm, hrep, norm_mat hg]
  exact mul_le_mul_of_nonneg_left (dist_le T' (by simp [T'.proj_lift, hp]))
    (Nat.cast_nonneg _)

theorem mem_wide_of_base_dist (hg : g.IsLawful) (hc : T.IsCoarse g T')
    {M : ℕ} {Y o : G'} (h : T.dist (T.blockBase g T' o) (T.blockBase g T' Y) ≤ M) :
    Y ∈ wide g T' M 1 {o} := by
  classical
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hd := (coarse_dist_le hg hc o Y).trans h
  obtain ⟨z, hz, hnorm⟩ := exists_shortest T' o Y
  refine Finset.mem_biUnion.mpr ⟨o, Finset.mem_singleton_self _, Finset.mem_image.mpr
    ⟨T'.lift o + z, ?_, by rw [map_add, T'.proj_lift, hz]; abel⟩⟩
  have hle : euclNorm (T'.lift o + z - T'.lift o) ≤ 1 * (M : ℝ) / g.side + 3 := by
    rw [add_sub_cancel_left, hnorm, one_mul]
    have h' : T'.dist o Y ≤ (M : ℝ) / g.side :=
      (le_div_iff₀ hside).mpr (by rwa [mul_comm])
    linarith
  refine Finset.mem_filter.mpr ⟨?_, hle⟩
  rw [Finset.mem_Icc]
  constructor <;> intro i
  all_goals
    have hi := (coord_abs_le z i).trans (by simpa using hle)
    have hk := hi.trans (Nat.le_ceil _)
    rw [abs_le] at hk
    simp only [Pi.add_apply, one_mul]
    first
    | exact_mod_cast (show ((T'.lift o i : ℤ) : ℝ) - (⌈(M : ℝ) / g.side + 3⌉₊ : ℕ) ≤
        (T'.lift o i : ℝ) + z i by linarith [hk.1])
    | exact_mod_cast (show (T'.lift o i : ℝ) + z i ≤
        (T'.lift o i : ℝ) + (⌈(M : ℝ) / g.side + 3⌉₊ : ℕ) by linarith [hk.2])

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')

private theorem fine_tip_le (e : EdgeOf G) : X.T.dist e.1 (X.T.tip e) ≤ 1 := by
  have h := ObsTorus.dist_le X.T (x := e.1) (y := X.T.tip e)
    (z := unitStep e.2) (by simp [Periods.tip, Periods.step])
  simpa only [ObsEnergy.unit_length] using h

theorem rootBase_dist {e f : EdgeOf G} (h : X.ker.root e f ≠ 0) :
    X.T.dist e.1 f.1 ≤ (cutRange X.M : ℝ) + 1 := by
  obtain ⟨⟨z, i⟩, hz, hk⟩ := ObsEnergy.foldKernel_ne_zero h
  change (X.T.proj z, i) = f at hz
  have hs : placeDist (edgePlace (X.T.lift e.1, e.2)) (edgePlace (z, i)) ≤ cutRange X.M := by
    by_contra hn
    exact hk (ite_eq_right hn)
  have he : edgePlace (X.T.lift e.1, e.2) =
      2 • X.T.lift e.1 + unitStep e.2 := by
    ext j
    simp [edgePlace, two_mul]
  have hf : edgePlace (z, i) = 2 • z + unitStep i := by
    ext j
    simp [edgePlace, two_mul]
  rw [placeDist, he, hf] at hs
  have htri := euclNorm_add_le
    (2 • X.T.lift e.1 + unitStep e.2 - (2 • z + unitStep i))
    (-unitStep e.2 + unitStep i)
  have htri' := euclNorm_add_le (-unitStep e.2) (unitStep i)
  rw [euclNorm_neg, ObsEnergy.unit_length, ObsEnergy.unit_length] at htri'
  rw [show 2 • X.T.lift e.1 + unitStep e.2 - (2 • z + unitStep i) +
      (-unitStep e.2 + unitStep i) = 2 • (X.T.lift e.1 - z) by
    rw [nsmul_sub]; abel, norm_two] at htri
  rw [← hz]
  change X.T.dist e.1 (X.T.proj z) ≤ _
  nth_rw 1 [← X.T.proj_lift e.1]
  exact (dist_sub_le X.T _ _).trans (by linarith)

theorem fineRow_site_dist {e : EdgeOf G} {i : Fin 2} {x : G}
    (h : X.rowK (.inl (i, e)) x ≠ 0) :
    X.T.dist e.1 x ≤ (cutRange X.M : ℝ) + 2 := by
  have hgrad (f : EdgeOf G) (hf : gradKer X.T.step f x ≠ 0) :
      X.T.dist f.1 x ≤ 1 := by
    rcases ObsEnergy.gradKer_ne_zero hf with rfl | he
    · exact (ObsTorus.dist_le X.T (z := 0) (by simp)).trans (by simp [euclNorm])
    · rw [he]
      exact fine_tip_le X f
  change rowKer X.T.step X.S.c₀ X.ker.root (i, e) x ≠ 0 at h
  unfold rowKer at h
  split_ifs at h
  · exact (hgrad e (right_ne_zero_of_mul h)).trans (by
      linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M)])
  · have hex : ∃ f, X.ker.root e f * gradKer X.T.step f x ≠ 0 := by
      by_contra! hn
      exact h ((tsum_congr hn).trans tsum_zero)
    obtain ⟨f, hf⟩ := hex
    exact (ObsEnergy.dist_triangle X.T e.1 f.1 x).trans
      (by linarith [rootBase_dist X (left_ne_zero_of_mul hf),
        hgrad f (right_ne_zero_of_mul hf)])

theorem blockBase_tip_dist (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (f : EdgeOf G') :
    X.T.dist (X.T.blockBase X.g X.T' f.1) (X.T.blockBase X.g X.T' (X.T'.tip f)) ≤ X.g.side := by
  have htip : X.T'.tip f = X.T'.proj (X.T'.lift f.1 + unitStep f.2) := by
    simp [Periods.tip, Periods.step, X.T'.proj_lift]
  change X.T.dist (X.T.siteOf X.g X.T' f.1 0) (X.T.siteOf X.g X.T' (X.T'.tip f) 0) ≤ _
  rw [htip, base_project hc]
  change X.T.dist (X.T.proj (X.g.mat *ᵥ X.T'.lift f.1 + 0))
    (X.T.proj (X.g.mat *ᵥ (X.T'.lift f.1 + unitStep f.2))) ≤ _
  rw [add_zero, Matrix.mulVec_add]
  apply (ObsTorus.dist_le X.T (z := X.g.mat *ᵥ unitStep f.2) (by simp)).trans
  rw [norm_mat hg, ObsEnergy.unit_length, mul_one]

private theorem rowMark_dist (hg : X.g.IsLawful) (e : EdgeOf G) (f : EdgeOf G')
    (a : G) (ha : a = e.1 ∨ a = X.T.tip e) :
    X.T.placeDist (X.T.bondPlace e) (X.g.coarsePlace (X.T'.lift f.1, f.2)) ≤
      X.T.dist a (X.T.blockBase X.g X.T' f.1) + 1 + 2 * X.g.side := by
  let b := X.g.mat *ᵥ X.T'.lift f.1
  let d := X.g.twiceCentre + X.g.mat *ᵥ unitStep f.2
  have hb : X.T.proj b = X.T.blockBase X.g X.T' f.1 := by
    simp [b, Periods.blockBase, Periods.siteOf]
  have he : X.g.coarsePlace (X.T'.lift f.1, f.2) = 2 • b + d := by
    have h : edgePlace (X.T'.lift f.1, f.2) = 2 • X.T'.lift f.1 + unitStep f.2 := by
      ext j
      simp [edgePlace, two_mul]
    unfold StepGrid.coarsePlace
    rw [h, Matrix.mulVec_add, Matrix.mulVec_smul]
    ext j
    simp [b, d]
    ring
  have hd := euclNorm_add_le X.g.twiceCentre (X.g.mat *ᵥ unitStep f.2)
  rw [norm_mat hg, ObsEnergy.unit_length, mul_one] at hd
  have hd' : euclNorm d ≤ 3 * X.g.side := by
    dsimp [d]
    linarith [centre_offset hg]
  have hrow : X.T.bondPlace e = 2 • X.T.lift e.1 + unitStep e.2 := by
    ext j
    simp [Periods.bondPlace, edgePlace, two_mul]
  rw [he, hrow]
  rcases ha with rfl | rfl
  · have h := placeDist_le (T := X.T) (X.T.lift e.1) b (unitStep e.2) d
    rw [X.T.proj_lift, hb, ObsEnergy.unit_length] at h
    linarith
  · rw [show 2 • X.T.lift e.1 + unitStep e.2 =
        2 • (X.T.lift e.1 + unitStep e.2) + -unitStep e.2 by rw [nsmul_add]; abel]
    have h := placeDist_le (T := X.T) (X.T.lift e.1 + unitStep e.2) b (-unitStep e.2) d
    rw [map_add, X.T.proj_lift, hb, euclNorm_neg, ObsEnergy.unit_length] at h
    change _ ≤ X.T.dist (X.T.tip e) (X.T.blockBase X.g X.T' f.1) + _ at h
    linarith [hd', Nat.cast_nonneg (α := ℝ) X.g.side]

theorem local_parent_mem (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {a x : G} {o : G'} (ha : X.T.blockOf X.g X.T' a = o)
    (hx : X.T.dist a x ≤ (X.M : ℝ) / 100)
    (hM : 1000 * ((X.g.side : ℝ) + 1) ≤ X.M) :
    X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o} := by
  apply mem_wide_of_base_dist hg hc
  have h₁ := base_parent_dist hg hc a
  rw [ha, ObsEnergy.dist_symm] at h₁
  have h₂ := base_parent_dist hg hc x
  linarith [ObsEnergy.dist_triangle X.T (X.T.blockBase X.g X.T' o) a
    (X.T.blockBase X.g X.T' (X.T.blockOf X.g X.T' x)),
    ObsEnergy.dist_triangle X.T a x (X.T.blockBase X.g X.T' (X.T.blockOf X.g X.T' x)),
    Nat.cast_nonneg (α := ℝ) X.g.side]

theorem fineParentSpread (s : StepState n G G') (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') {e : EdgeOf G} {i : Fin 2} {a x : G} {o : G'}
    (ha : a = e.1 ∨ a = X.T.tip e) (hao : X.T.blockOf X.g X.T' a = o)
    (hrow : Sum.inl (i, e) ∈ X.rows s.B s.m)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hx : X.T.dist a x ≤ (X.M : ℝ) / 100)
    (hM : 1000 * ((X.g.side : ℝ) + 1) ≤ X.M) :
    ‖(s.V o : Amb n) - X.parent s.V x‖ ≤
        4 * (1 + (X.M : ℝ) / 100 / X.g.side) * (4 * X.u') := by
  classical
  rw [← hao]
  apply ParentSpread.proof X.g G G' X.T X.T' n s.V a x _ _ hg hc hx
  intro f hf
  have h₁ := base_parent_dist hg hc a
  rw [hao, ObsEnergy.dist_symm] at h₁
  have h₂ := ObsEnergy.dist_triangle X.T (X.T.blockBase X.g X.T' o) a
    (X.T.blockBase X.g X.T' f.1)
  have hb : f.1 ∈ wide X.g X.T' X.M 1 {o} := by
    apply mem_wide_of_base_dist hg hc
    linarith [Nat.cast_nonneg (α := ℝ) X.g.side]
  have ht : X.T'.tip f ∈ wide X.g X.T' X.M 1 {o} := by
    apply mem_wide_of_base_dist hg hc
    linarith [ObsEnergy.dist_triangle X.T (X.T.blockBase X.g X.T' o)
      (X.T.blockBase X.g X.T' f.1) (X.T.blockBase X.g X.T' (X.T'.tip f)),
      blockBase_tip_dist X hg hc f, Nat.cast_nonneg (α := ℝ) X.g.side]
  have hm : f ∈ X.T'.bondsIn (wide X.g X.T' X.M 1 {o}) := by
    classical
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, Finset.mem_univ _⟩, ht⟩
  apply (hgood f hm ?_).le
  intro hmarked
  apply (Finset.mem_filter.mp hrow).2
  refine ⟨Sum.inr (Sum.inr f), hmarked, ?_⟩
  change X.T.placeDist (X.T.bondPlace e) (X.g.coarsePlace (X.T'.lift f.1, f.2)) ≤ _
  linarith [rowMark_dist X hg e f a ha, Nat.cast_nonneg (α := ℝ) X.g.side]

theorem fineRow_near (hM : 1000 * ((X.g.side : ℝ) + 1) ≤ X.M)
    {a : G} {e : EdgeOf G} {i : Fin 2} {x : G}
    (ha : a = e.1 ∨ a = X.T.tip e) (hx : X.rowK (.inl (i, e)) x ≠ 0) :
    X.T.dist a x ≤ (X.M : ℝ) / 100 := by
  have hr : (cutRange X.M : ℝ) ≤ (X.M : ℝ) / 1000000 := by
    have h₁ := Nat.div_mul_le_self (X.M / 10 ^ 5) 10
    have h₂ := Nat.div_mul_le_self X.M (10 ^ 5)
    have h₁' : ((X.M / 10 ^ 5 / 10 : ℕ) : ℝ) * 10 ≤ (X.M / 10 ^ 5 : ℕ) := by
      exact_mod_cast h₁
    have h₂' : ((X.M / 10 ^ 5 : ℕ) : ℝ) * 10 ^ 5 ≤ X.M := by
      exact_mod_cast h₂
    unfold cutRange
    linarith
  have h := fineRow_site_dist X hx
  rcases ha with rfl | rfl
  · linarith [Nat.cast_nonneg (α := ℝ) X.g.side]
  · linarith [ObsEnergy.dist_triangle X.T (X.T.tip e) e.1 x,
      (ObsEnergy.dist_symm X.T (X.T.tip e) e.1).trans_le (fine_tip_le X e),
      Nat.cast_nonneg (α := ℝ) X.g.side]

theorem sites_iff (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (x : G) :
    x ∈ X.sites B ↔ X.T.blockOf X.g X.T' x ∈ B := by
  classical
  constructor
  · intro hx
    obtain ⟨Y, hY, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    simpa only [LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y hk] using hY
  · intro hx
    obtain ⟨⟨Y, k⟩, rfl⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
    rw [ObsEnergy.blockSiteEquiv_apply, LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y k.property]
      at hx
    exact Finset.mem_biUnion.mpr ⟨Y, hx, Finset.mem_image.mpr
      ⟨k, k.property, ObsEnergy.blockSiteEquiv_apply hg hc (Y, k) |>.symm⟩⟩

theorem avgRow_parent (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) {Y : G'} {x : G} (hx : X.rowK (.inr Y) x ≠ 0) :
    X.T.blockOf X.g X.T' x = Y := by
  obtain ⟨⟨Z, k⟩, rfl⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
  have hh : X.ker.avg Y (ObsEnergy.blockSiteEquiv hg hc (Z, k)) ≠ 0 := by
    simpa [StepOn.rowK] using hx
  change foldKernel X.T'.lift X.T.proj X.O.avg Y (ObsEnergy.blockSiteEquiv hg hc (Z, k)) ≠ 0 at hh
  rw [havg, ObsEnergy.avg_at_site hg hc] at hh
  have hZY : Z = Y := by
    by_contra hn
    exact hh (ite_eq_right hn)
  rw [ObsEnergy.blockSiteEquiv_apply, LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Z k.property, hZY]

theorem root_edge_mem (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {B : Finset G'} {o : G'} {e f : EdgeOf G} {a : G}
    (ha : a = e.1 ∨ a = X.T.tip e) (hao : X.T.blockOf X.g X.T' a = o)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ B)
    (hM : 1000 * ((X.g.side : ℝ) + 1) ≤ X.M) (hf : X.ker.root e f ≠ 0) :
    f ∈ X.edges B := by
  classical
  have hr : (cutRange X.M : ℝ) ≤ (X.M : ℝ) / 1000000 := by
    have h₁ : ((X.M / 10 ^ 5 / 10 : ℕ) : ℝ) * 10 ≤ (X.M / 10 ^ 5 : ℕ) := by
      exact_mod_cast Nat.div_mul_le_self (X.M / 10 ^ 5) 10
    have h₂ : ((X.M / 10 ^ 5 : ℕ) : ℝ) * 10 ^ 5 ≤ X.M := by
      exact_mod_cast Nat.div_mul_le_self X.M (10 ^ 5)
    unfold cutRange
    linarith
  have ha' : X.T.dist a e.1 ≤ 1 := by
    rcases ha with rfl | rfl
    · exact (ObsTorus.dist_le X.T (z := 0) (by simp)).trans (by simp [euclNorm])
    · rw [ObsEnergy.dist_symm]
      exact fine_tip_le X e
  have hd := rootBase_dist X hf
  have hbase : X.T.dist a f.1 ≤ (X.M : ℝ) / 100 := by
    linarith [ObsEnergy.dist_triangle X.T a e.1 f.1, Nat.cast_nonneg (α := ℝ) X.g.side]
  have htip : X.T.dist a (X.T.tip f) ≤ (X.M : ℝ) / 100 := by
    linarith [ObsEnergy.dist_triangle X.T a e.1 f.1,
      ObsEnergy.dist_triangle X.T a f.1 (X.T.tip f), fine_tip_le X f,
      Nat.cast_nonneg (α := ℝ) X.g.side]
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨(sites_iff X hg hc B f.1).mpr (hB (local_parent_mem X hg hc hao hbase hM)),
      Finset.mem_univ _⟩,
    (sites_iff X hg hc B (X.T.tip f)).mpr (hB (local_parent_mem X hg hc hao htip hM))⟩

theorem row_support (s : StepState n G G') (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg)
    {o : G'} {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m) (ho : X.IsRowAt h o)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hM : 1000 * ((X.g.side : ℝ) + 1) ≤ X.M)
    (hu : 0 ≤ X.u') {x : G} (hx : X.rowK h x ≠ 0) :
    X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o} ∧
      ‖(X.parent s.V x : Amb n) - s.V o‖ ≤ 16 * (1 + X.M) * X.u' := by
  cases h with
  | inl r =>
    obtain ⟨i, e⟩ := r
    have ha : ∃ a, (a = e.1 ∨ a = X.T.tip e) ∧ X.T.blockOf X.g X.T' a = o := by
      rcases ho with h₁ | h₂
      · exact ⟨e.1, Or.inl rfl, h₁⟩
      · exact ⟨X.T.tip e, Or.inr rfl, h₂⟩
    obtain ⟨a, ha, hao⟩ := ha
    have hnear := fineRow_near X hM ha hx
    refine ⟨local_parent_mem X hg hc hao hnear hM, ?_⟩
    rw [norm_sub_rev]
    refine (fineParentSpread X s hg hc ha hao hh hgood hnear hM).trans ?_
    have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
    have hm : (0 : ℝ) ≤ X.M := Nat.cast_nonneg _
    have hdiv : (X.M : ℝ) / 100 / X.g.side ≤ X.M := by
      apply (div_le_iff₀ (by linarith : (0 : ℝ) < X.g.side)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hs hm]
    nlinarith [mul_le_mul_of_nonneg_right hdiv hu]
  | inr Y =>
    have hy : Y = o := ho
    subst o
    have hp := avgRow_parent X hg hc havg hx
    rw [hp]
    refine ⟨?_, ?_⟩
    · have hz : X.T.dist x x ≤ (X.M : ℝ) / 100 :=
        (ObsTorus.dist_le X.T (z := 0) (by simp)).trans (by simp [euclNorm]; positivity)
      simpa only [hp] using local_parent_mem X hg hc hp hz hM
    · simp only [StepOn.parent, hp, sub_self, norm_zero]
      positivity

end SigmaModel.ExpSquareTangent
