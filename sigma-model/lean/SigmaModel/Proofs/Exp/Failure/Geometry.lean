module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Grid.Geometry
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-!
# Geometry for the failure witnesses (L1583–L1585)

A site's parent block is represented by its lattice index. Failure labels sufficiently
far from marks meet the hypotheses of the margin estimate at their parent blocks.
-/

public section

open scoped Matrix

namespace SigmaModel.ExpFailure

open ObsTorus

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {g : StepGrid} {T : Periods G} {T' : Periods G'}

theorem blockOf_project (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : Lattice) :
    T.blockOf g T' (T.proj x) = T'.proj (g.index x) := by
  have hp : T.proj (T.lift (T.proj x) - x) = 0 := by simp [T.proj_lift]
  obtain ⟨Y, hY, he⟩ := (hc _).mp hp
  change T'.proj (g.index (T.lift (T.proj x))) = _
  rw [show T.lift (T.proj x) = x + g.mat *ᵥ Y by rw [← he]; abel,
    hg.index_add, map_add, hY, add_zero]

theorem blockOf_siteOf (hg : g.IsLawful) (hc : T.IsCoarse g T') (o : G') {k : Lattice}
    (hk : k ∈ g.block) : T.blockOf g T' (T.siteOf g T' o k) = o := by
  unfold Periods.siteOf
  rw [blockOf_project hg hc, add_comm, hg.index_add,
    (ObsGrid.mem_block_iff_index hg _).mp hk, zero_add, T'.proj_lift]

theorem exists_siteOf (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : G) :
    ∃ k ∈ g.block, T.siteOf g T' (T.blockOf g T' x) k = x := by
  let z := T.lift x
  let Y := g.index z
  let k := z - g.mat *ᵥ Y
  have hk : g.index k = 0 := by
    have h := hg.index_add k Y
    have he : k + g.mat *ᵥ Y = z := sub_add_cancel _ _
    rw [he] at h
    change Y = g.index k + Y at h
    exact (add_right_cancel ((zero_add Y).trans h)).symm
  refine ⟨k, (ObsGrid.mem_block_iff_index hg _).mpr hk, ?_⟩
  have hp : T.proj (g.mat *ᵥ (T'.lift (T'.proj Y) - Y)) = 0 :=
    (hc _).mpr ⟨_, by simp [T'.proj_lift], rfl⟩
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at hp
  change T.proj (g.mat *ᵥ T'.lift (T'.proj Y) + k) = x
  rw [map_add, hp, ← map_add]
  simpa [k, z, add_comm] using T.proj_lift x

private theorem place_bound (T : Periods G) (a b p : Lattice) (hp : T.proj p = 0) :
    T.placeDist a b ≤ euclNorm (a - b + 2 • p) / 2 := by
  unfold Periods.placeDist
  refine ciInf_le (f := fun z : {z : Lattice // T.proj z = 0} =>
    euclNorm (a - b + 2 • (z : Lattice)) / 2) ?_ ⟨p, hp⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact div_nonneg (ObsTorus.euclNorm_nonneg _) two_pos.le

/-- A bound between representative places transfers to distances from any mark. -/
private theorem place_move (T : Periods G) (a b c p : Lattice) (hp : T.proj p = 0)
    (r : ℝ) (hr : euclNorm (a - b + 2 • p) / 2 ≤ r) :
    T.placeDist a c ≤ r + T.placeDist b c := by
  have : Nonempty {z : Lattice // T.proj z = 0} := ⟨⟨0, map_zero _⟩⟩
  rw [← sub_le_iff_le_add']
  unfold Periods.placeDist
  apply le_ciInf
  intro q
  rw [sub_le_iff_le_add']
  refine (place_bound T a c (p + q.val) (by simp [hp, q.property])).trans ?_
  rw [show a - c + 2 • (p + q.val) = (a - b + 2 • p) + (b - c + 2 • q.val) by abel]
  linarith [ObsTorus.euclNorm_add_le (a - b + 2 • p) (b - c + 2 • q.val)]

private theorem centre_norm (g : StepGrid) (x Y : Lattice) :
    euclNorm (2 • x - g.blockPlace Y) = 2 * g.centreDist x Y := by
  have hc (i : Fin 2) : (((2 • x - g.blockPlace Y : Lattice) i : ℤ) : ℝ) =
      2 * ((x i : ℝ) - g.centre Y i) := by
    simp [StepGrid.centre, StepGrid.blockPlace, Pi.sub_apply]
    ring
  unfold euclNorm StepGrid.centreDist
  rw [hc 0, hc 1, show ∀ a b : ℝ, (2 * a) ^ 2 + (2 * b) ^ 2 = 4 * (a ^ 2 + b ^ 2)
    from fun a b => by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem site_parent_move (hg : g.IsLawful) (hc : T.IsCoarse g T') (x : G) (a : Lattice) :
    T.placeDist (T.sitePlace x) a ≤ g.side +
      T.placeDist (g.blockPlace (T'.lift (T.blockOf g T' x))) a := by
  let Y := g.index (T.lift x)
  let Q := T'.lift (T'.proj Y)
  let p := g.mat *ᵥ (Q - Y)
  have hp : T.proj p = 0 := (hc _).mpr ⟨Q - Y, by simp [Q, T'.proj_lift], rfl⟩
  apply place_move T _ _ _ p hp
  have he : T.sitePlace x - g.blockPlace Q + 2 • p = 2 • T.lift x - g.blockPlace Y := by
    ext i
    simp [Periods.sitePlace, StepGrid.blockPlace, p, Matrix.mulVec_sub]
    ring
  change euclNorm (T.sitePlace x - g.blockPlace Q + 2 • p) / 2 ≤ _
  rw [he, centre_norm]
  linarith [(IndexSpread.proof g hg (T.lift x) (T.lift x)).2.1]

theorem bond_parent_move (hg : g.IsLawful) (hc : T.IsCoarse g T') (e : EdgeOf G)
    (a : Lattice) :
    T.placeDist (T.bondPlace e) a ≤ g.side + 1 / 2 +
      T.placeDist (g.blockPlace (T'.lift (T.blockOf g T' e.1))) a := by
  have h := place_move T (T.bondPlace e) (T.sitePlace e.1) a 0 (map_zero _) (1 / 2) (by
    have he : T.bondPlace e - T.sitePlace e.1 + 2 • (0 : Lattice) = unitStep e.2 := by
      ext i
      simp [Periods.bondPlace, Periods.sitePlace, edgePlace, two_mul]
    rw [he, ObsEnergy.unit_length])
  linarith [site_parent_move hg hc e.1 a]

theorem wide_subset_support {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')
    (l : StepLabel G G') (o : G') (ho : o ∈ X.place l) :
    wide X.g X.T' X.M 1 {o} ⊆ X.supp l := by
  classical
  intro y hy
  simp only [wide, Finset.singleton_biUnion, Finset.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  unfold StepOn.supp wide
  apply Finset.mem_biUnion.mpr
  refine ⟨o, ho, Finset.mem_image.mpr ⟨z, ?_, rfl⟩⟩
  have hr : (1 : ℝ) * X.M / X.g.side + 3 ≤
      (if l.IsMark then 50 else 20) * X.M / X.g.side + 3 := by
    gcongr
    split <;> norm_num
  simp only [planeBall, Finset.mem_filter, Finset.mem_Icc] at hz ⊢
  have hn : (⌈1 * (X.M : ℝ) / X.g.side + 3⌉₊ : ℤ) ≤
      (⌈(if l.IsMark then (50 : ℝ) else 20) * X.M / X.g.side + 3⌉₊ : ℤ) := by
    exact_mod_cast Nat.ceil_le_ceil hr
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, hz.2.trans hr⟩
  · exact le_trans (sub_le_sub_left hn _) (hz.1.1 i)
  · exact le_trans (hz.1.2 i) (add_le_add_right hn _)

end SigmaModel.ExpFailure
