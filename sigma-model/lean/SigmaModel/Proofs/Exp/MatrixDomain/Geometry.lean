module

public import SigmaModel.Statements.Exp.Terms
import SigmaModel.Proofs.Obs.TorusStep.ParentSpread
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Fold.BlockSupport

/-!
# Parent chords for RestrictedMatrixWalkDomain (L1244–L1248, L1604–L1608)

A free endpoint excludes nearby marked output bonds. The whole path stays inside the
wide neighbourhood of its parent block.
-/

public section

namespace SigmaModel.ExpMatrixDomain

open ObsTorus ObsEnergy
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem parent_mem {g : StepGrid} {T : Periods G} {T' : Periods G'}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') {R : Finset G'} {x : G}
    (hx : x ∈ sitesOf g T T' R) : T.blockOf g T' x ∈ R := by
  classical
  obtain ⟨Y, hY, h⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
  have he : T.proj (T.lift (T.siteOf g T' Y k) - (g.mat *ᵥ T'.lift Y + k)) = 0 := by
    rw [map_sub, T.proj_lift, ← Periods.siteOf, sub_self]
  obtain ⟨p, hp, heq⟩ := (hc _).mp he
  have h : T.lift (T.siteOf g T' Y k) = k + g.mat *ᵥ (T'.lift Y + p) := by
    rw [Matrix.mulVec_add, ← heq]
    abel
  change T'.proj (g.index (T.lift (T.siteOf g T' Y k))) ∈ R
  rw [h, hg.index_add, (ObsFold.mem_block hg k).mp hk, zero_add, map_add, T'.proj_lift,
    hp, add_zero]
  exact hY

private theorem parent_base_dist {g : StepGrid} {T : Periods G} {T' : Periods G'}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : G) :
    T.dist x (T.blockBase g T' (T.blockOf g T' x)) ≤ 2 * g.side := by
  change T.dist x (T.siteOf g T' (T'.proj (g.index (T.lift x))) 0) ≤ _
  rw [base_project hc]
  have h := dist_sub_le T (T.lift x) (g.mat *ᵥ g.index (T.lift x))
  rw [T.proj_lift] at h
  exact h.trans (by
    linarith [base_displacement hg (T.lift x) (g.index (T.lift x)),
      (IndexSpread.proof g hg (T.lift x) (T.lift x)).2.1])

private theorem base_scale {g : StepGrid} {T : Periods G} {T' : Periods G'}
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (Y Z : G') :
    (g.side : ℝ) * T'.dist Y Z ≤ T.dist (T.blockBase g T' Y) (T.blockBase g T' Z) := by
  obtain ⟨w, hw, hn⟩ := exists_shortest T (T.blockBase g T' Y) (T.blockBase g T' Z)
  change T.proj w = T.proj (g.mat *ᵥ T'.lift Z + 0) -
    T.proj (g.mat *ᵥ T'.lift Y + 0) at hw
  simp only [add_zero] at hw
  have hzero : T.proj (w - g.mat *ᵥ (T'.lift Z - T'.lift Y)) = 0 := by
    rw [Matrix.mulVec_sub, map_sub, map_sub, hw, sub_self]
  obtain ⟨v, hv, he⟩ := (hc _).mp hzero
  have hw' : w = g.mat *ᵥ (T'.lift Z - T'.lift Y + v) := by
    rw [Matrix.mulVec_add, ← he]
    abel
  have hd := ObsTorus.dist_le T' (x := Y) (y := Z)
    (z := T'.lift Z - T'.lift Y + v) (by simp [T'.proj_lift, hv])
  rw [← hn, hw', norm_mat hg]
  exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

private theorem mem_wide_of_dist {g : StepGrid} {T' : Periods G'} {M : ℕ}
    (hg : g.IsLawful) {R : Finset G'} {Y Z : G'} (hY : Y ∈ R)
    (hd : (g.side : ℝ) * T'.dist Y Z ≤ M) : Z ∈ wide g T' M 1 R := by
  classical
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  obtain ⟨w, hw, hn⟩ := exists_shortest T' Y Z
  let z := T'.lift Y + w
  have hz : T'.proj z = Z := by simp [z, T'.proj_lift, hw]
  have hnorm : euclNorm (z - T'.lift Y) ≤ (1 : ℝ) * M / g.side + 3 := by
    have hdiv := (le_div_iff₀ hs).2 (by linarith : T'.dist Y Z * g.side ≤ M)
    simpa only [one_mul, z, add_sub_cancel_left, hn] using
      hdiv.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3))
  refine Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_image.mpr ⟨z, ?_, hz⟩⟩
  refine Finset.mem_filter.mpr ⟨?_, hnorm⟩
  rw [Finset.mem_Icc]
  constructor <;> intro i
  all_goals
    have hi := (coord_abs_le (z - T'.lift Y) i).trans hnorm
    have hc := Nat.le_ceil ((1 : ℝ) * M / g.side + 3)
    have hc' : |((z - T'.lift Y) i : ℤ)| ≤
        (⌈(1 : ℝ) * M / g.side + 3⌉₊ : ℤ) := by
      exact_mod_cast hi.trans hc
    have he := abs_le.mp hc'
    simp only [Pi.sub_apply] at he
    first | change T'.lift Y i - (⌈(1 : ℝ) * M / g.side + 3⌉₊ : ℤ) ≤ z i
          | change z i ≤ T'.lift Y i + (⌈(1 : ℝ) * M / g.side + 3⌉₊ : ℤ)
    omega

private theorem eucl_two (z : Lattice) : euclNorm (2 • z) = 2 * euclNorm z := by
  unfold euclNorm
  simp only [two_nsmul, Pi.add_apply, Int.cast_add]
  rw [show ∀ a b : ℝ, (a + a) ^ 2 + (b + b) ^ 2 = 4 * (a ^ 2 + b ^ 2) by
    intros; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]

private theorem centre_offset (g : StepGrid) (hg : g.IsLawful) :
    euclNorm g.twiceCentre ≤ 2 * g.side := by
  have he : euclNorm g.twiceCentre = 2 * g.centreDist 0 0 := by
    unfold euclNorm StepGrid.centreDist
    simp only [StepGrid.centre, Matrix.mulVec_zero, Pi.zero_apply, Int.cast_zero, add_zero,
      zero_sub, neg_sq]
    rw [show ∀ a b : ℝ, a ^ 2 + b ^ 2 = 4 * ((a / 2) ^ 2 + (b / 2) ^ 2) by
      intros; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
  rw [he]
  have h := (IndexSpread.proof g hg 0 0).2.1
  rw [hg.origin] at h
  linarith

private theorem coarse_place_eq (g : StepGrid) (z : Lattice) (i : Fin 2) :
    g.coarsePlace (z, i) = 2 • (g.mat *ᵥ z) + (g.twiceCentre + g.mat *ᵥ unitStep i) := by
  have he : edgePlace (z, i) = 2 • z + unitStep i := by
    ext j
    simp [edgePlace, two_mul]
  unfold StepGrid.coarsePlace
  rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
  ext j
  simp
  ring

private theorem coarse_place_near {g : StepGrid} {T : Periods G} {T' : Periods G'}
    (hg : g.IsLawful) (x : G) (f : EdgeOf G') :
    T.placeDist (T.sitePlace x) (g.coarsePlace (T'.lift f.1, f.2)) ≤
      T.dist x (T.blockBase g T' f.1) + 2 * g.side := by
  obtain ⟨w, hw, hn⟩ := exists_shortest T x (T.blockBase g T' f.1)
  let b := g.mat *ᵥ T'.lift f.1
  let p := b - (T.lift x + w)
  have hp : T.proj p = 0 := by
    change T.proj (b - (T.lift x + w)) = 0
    rw [map_sub, map_add, T.proj_lift, hw]
    change T.proj b - (x + (T.proj (b + 0) - x)) = 0
    simp
  unfold Periods.placeDist
  have hle := ciInf_le (f := fun z : {z : Lattice // T.proj z = 0} =>
    euclNorm (T.sitePlace x - g.coarsePlace (T'.lift f.1, f.2) + 2 • (z : Lattice)) / 2)
    (⟨0, by rintro _ ⟨z, rfl⟩; exact div_nonneg (euclNorm_nonneg _) (by norm_num)⟩)
    ⟨p, hp⟩
  refine hle.trans ?_
  rw [Periods.sitePlace, coarse_place_eq]
  change euclNorm (2 • T.lift x - (2 • b + (g.twiceCentre + g.mat *ᵥ unitStep f.2)) +
    2 • p) / 2 ≤ _
  rw [show 2 • T.lift x - (2 • b + (g.twiceCentre + g.mat *ᵥ unitStep f.2)) +
      2 • p = -(2 • w + (g.twiceCentre + g.mat *ᵥ unitStep f.2)) by
      dsimp [p]; abel, ObsTorus.euclNorm_neg]
  have h₁ := ObsTorus.euclNorm_add_le (2 • w) (g.twiceCentre + g.mat *ᵥ unitStep f.2)
  have h₂ := ObsTorus.euclNorm_add_le g.twiceCentre (g.mat *ᵥ unitStep f.2)
  rw [eucl_two, hn] at h₁
  rw [norm_mat hg, unit_length, mul_one] at h₂
  linarith [centre_offset g hg, Nat.cast_nonneg (α := ℝ) g.side]

private theorem coarse_tip_dist (T' : Periods G') (f : EdgeOf G') :
    T'.dist f.1 (T'.tip f) ≤ 1 := by
  rw [← unit_length f.2]
  exact ObsTorus.dist_le T' (by simp [Periods.tip, Periods.step])

/-- On an ordinary precision link, all parent bonds are short by the good-region test. -/
theorem parent_chord {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')
    (s : StepState n G G') (R : Finset G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hu' : X.u' ≤ 2 * X.u)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 R))
    (x y : X.freeIn s R) (hxy : X.T.dist x y ≤ X.range) :
    ‖(X.walkT s R x : Amb n) - X.walkT s R y‖ ≤ 32 * (1 + (X.M : ℝ)) * X.u := by
  classical
  have hfree : ¬ X.Near s.m 3 (X.T.sitePlace x) :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp x.property).1).2
  have hparent : X.T.blockOf X.g X.T' x ∈ R :=
    parent_mem hg hc (Finset.mem_inter.mp x.property).2
  have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hr : 100000 * (X.range : ℝ) ≤ X.M := by
    exact_mod_cast Nat.mul_div_le X.M 100000
  have hr₀ : (0 : ℝ) ≤ X.range := Nat.cast_nonneg _
  have hchord (f : EdgeOf G')
      (hf : X.T.dist x (X.T.blockBase X.g X.T' f.1) ≤ 2 * X.range + 8 * X.g.side) :
      ‖X.T'.diff s.V f‖ ≤ 4 * X.u' := by
    have hb := base_scale hg hc (X.T.blockOf X.g X.T' x) f.1
    have htri := dist_triangle X.T (X.T.blockBase X.g X.T' (X.T.blockOf X.g X.T' x))
      x (X.T.blockBase X.g X.T' f.1)
    rw [dist_symm X.T _ (x : G)] at htri
    have hbase := parent_base_dist hg hc (x : G)
    have hdist : (X.g.side : ℝ) * X.T'.dist (X.T.blockOf X.g X.T' x) f.1 ≤
        2 * X.range + 10 * X.g.side := by linarith
    have htip := mul_le_mul_of_nonneg_left
      (dist_triangle X.T' (X.T.blockOf X.g X.T' x) f.1 (X.T'.tip f))
      (show (0 : ℝ) ≤ X.g.side by positivity)
    rw [mul_add] at htip
    have ht := mul_le_mul_of_nonneg_left (coarse_tip_dist X.T' f)
      (show (0 : ℝ) ≤ X.g.side by positivity)
    rw [mul_one] at ht
    have hmem : f ∈ X.T'.bondsIn (wide X.g X.T' X.M 1 R) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr
        ⟨mem_wide_of_dist hg hparent (by linarith), Finset.mem_univ _⟩,
        mem_wide_of_dist hg hparent (by linarith)⟩
    have hmark : Sum.inr (Sum.inr f) ∉ s.m := by
      intro hm
      apply hfree
      refine ⟨_, hm, ?_⟩
      exact (coarse_place_near hg (x : G) f).trans (by linarith)
    exact (hgood f hmem hmark).le
  have h := ParentSpread.proof X.g G G' X.T X.T' n s.V x y X.range (4 * X.u')
    hg hc hxy hchord
  change ‖(X.walkT s R x : Amb n) - X.walkT s R y‖ ≤ _ at h
  have hdiv : (X.range : ℝ) / X.g.side ≤ X.M := by
    exact (div_le_self hr₀ hs).trans (by linarith)
  have hpu : 0 ≤ X.u' := by
    have hpos := hchord (X.T.blockOf X.g X.T' x, 0)
      ((parent_base_dist hg hc x).trans (by linarith))
    linarith [norm_nonneg (X.T'.diff s.V (X.T.blockOf X.g X.T' x, 0))]
  calc
    _ ≤ 4 * (1 + (X.range : ℝ) / X.g.side) * (4 * X.u') := h
    _ ≤ 4 * (1 + (X.M : ℝ)) * (4 * X.u') := by gcongr
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 16 * (1 + (X.M : ℝ)) by positivity)
      linarith

end SigmaModel.ExpMatrixDomain


