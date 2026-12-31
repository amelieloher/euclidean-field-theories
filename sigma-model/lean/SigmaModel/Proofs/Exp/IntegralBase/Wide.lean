module

public import SigmaModel.Statements.Exp.Weights
public import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Obs.Fold.BlockSupport

/-! Buffers around the labels of SelectionIntegralBase, L1471 and L1501. -/

public section

namespace SigmaModel.IntegralBase

open scoped Matrix

theorem planeBall_mem_iff {c z : Lattice} {r : ℝ} :
    z ∈ planeBall c r ↔ euclNorm (z - c) ≤ r := by
  classical
  rw [planeBall, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun hz => ?_⟩
  have hb (i : Fin 2) : c i - (⌈r⌉₊ : ℤ) ≤ z i ∧ z i ≤ c i + ⌈r⌉₊ := by
    have hi := (ObsTorus.coord_abs_le (z - c) i).trans (hz.trans (Nat.le_ceil r))
    change |((z i - c i : ℤ) : ℝ)| ≤ (⌈r⌉₊ : ℝ) at hi
    have hi' : |z i - c i| ≤ (⌈r⌉₊ : ℤ) := by exact_mod_cast hi
    obtain ⟨hl, hu⟩ := abs_le.mp hi'
    constructor <;> omega
  exact ⟨⟨fun i => (hb i).1, fun i => (hb i).2⟩, hz⟩

theorem wide_mono {G : Type} [AddCommGroup G] (g : StepGrid) (T : Periods G) (M : ℕ)
    {a b : ℝ} (hab : a ≤ b) {P Q : Finset G} (hPQ : P ⊆ Q) :
    wide g T M a P ⊆ wide g T M b Q := by
  classical
  intro y hy
  obtain ⟨Y, hY, hy'⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy'
  refine Finset.mem_biUnion.mpr ⟨Y, hPQ hY, Finset.mem_image.mpr ⟨z, ?_, rfl⟩⟩
  exact planeBall_mem_iff.mpr ((planeBall_mem_iff.mp hz).trans (by gcongr))

theorem wide_place_subset {G : Type} [AddCommGroup G] (g : StepGrid) (T : Periods G)
    (M : ℕ) {a : ℝ} (ha : 0 ≤ a) (P : Finset G) : P ⊆ wide g T M a P := by
  classical
  intro y hy
  refine Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨T.lift y, ?_, T.proj_lift y⟩⟩
  rw [planeBall_mem_iff, sub_self]
  simp [euclNorm]
  positivity

/-- The two three-block margins fit into the outer buffer once its extra radius exceeds
three block sides. -/
theorem wide_chain {G : Type} [AddCommGroup G] (g : StepGrid) (T : Periods G) (M : ℕ)
    {a b c : ℝ} (h : a * M / g.side + 3 + (b * M / g.side + 3) ≤ c * M / g.side + 3)
    {P : Finset G} {y : G} (hy : y ∈ wide g T M a P) :
    wide g T M b {y} ⊆ wide g T M c P := by
  classical
  obtain ⟨Y, hY, hy'⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨z, hz, hy⟩ := Finset.mem_image.mp hy'
  intro x hx
  obtain ⟨y', hy', hx'⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx'
  have hy'y : y' = y := Finset.mem_singleton.mp hy'
  subst y'
  refine Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_image.mpr
    ⟨w + (z - T.lift y), ?_, by simp [hy, T.proj_lift]⟩⟩
  rw [planeBall_mem_iff] at hz hw ⊢
  calc
    _ = euclNorm ((z - T.lift Y) + (w - T.lift y)) := by congr 1; abel
    _ ≤ euclNorm (z - T.lift Y) + euclNorm (w - T.lift y) := ObsLoads.euclNorm_add_le _ _
    _ ≤ _ := (add_le_add hz hw).trans h

theorem blockOf_proj {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (g : StepGrid) (T : Periods G) (T' : Periods G')
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (z : Lattice) :
    T.blockOf g T' (T.proj z) = T'.proj (g.index z) := by
  have h : T.proj (T.lift (T.proj z) - z) = 0 := by simp [map_sub, T.proj_lift]
  obtain ⟨p, hp, he⟩ := (hc _).mp h
  unfold Periods.blockOf
  rw [show T.lift (T.proj z) = z + g.mat *ᵥ p by rw [← he]; abel,
    hg.index_add, map_add, hp, add_zero]

theorem blockOf_siteOf {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (g : StepGrid) (T : Periods G) (T' : Periods G')
    (hg : g.IsLawful) (hc : T.IsCoarse g T') (Y : G') {k : Lattice} (hk : k ∈ g.block) :
    T.blockOf g T' (T.siteOf g T' Y k) = Y := by
  unfold Periods.siteOf
  rw [blockOf_proj g T T' hg hc, add_comm, hg.index_add, (ObsFold.mem_block hg k).mp hk,
    zero_add, T'.proj_lift]

theorem sites_block {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (g : StepGrid) (T : Periods G) (T' : Periods G')
    (hg : g.IsLawful) (hc : T.IsCoarse g T') {P : Finset G'} {x : G}
    (hx : x ∈ sitesOf g T T' P) : T.blockOf g T' x ∈ P := by
  classical
  obtain ⟨Y, hY, hx'⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx'
  simpa [blockOf_siteOf g T T' hg hc Y hk] using hY

theorem place_triangle (a b c : Lattice) :
    placeDist a c ≤ placeDist a b + placeDist b c := by
  unfold placeDist
  rw [show a - c = (a-b)+(b-c) by abel]
  linarith [ObsLoads.euclNorm_add_le (a-b) (b-c)]

theorem place_symm (a b : Lattice) : placeDist a b = placeDist b a := by
  unfold placeDist
  rw [← ObsLoads.euclNorm_neg, neg_sub]

theorem place_centre (g : StepGrid) (x Y : Lattice) :
    placeDist (2 • x) (g.blockPlace Y) = g.centreDist x Y := by
  unfold placeDist euclNorm StepGrid.centreDist StepGrid.blockPlace StepGrid.centre
  simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

theorem place_blocks (g : StepGrid) (hg : g.IsLawful) (Y Z : Lattice) :
    placeDist (g.blockPlace Y) (g.blockPlace Z) = g.side * euclNorm (Y - Z) := by
  rw [← ((IndexSpread.proof g hg 0 0).2.2 Y Z)]
  unfold placeDist euclNorm StepGrid.blockPlace StepGrid.centre
  simp only [Pi.sub_apply, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

theorem place_bond_base (e : EdgeOf Lattice) :
    placeDist (edgePlace e) (2 • e.1) = 1 / 2 := by
  unfold placeDist edgePlace euclNorm
  simp only [Pi.sub_apply, nsmul_eq_mul, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat]
  rcases e with ⟨x, i⟩
  fin_cases i <;> norm_num [unitStep, Pi.single_apply]

theorem place_coarse_base (g : StepGrid) (hg : g.IsLawful) (e : EdgeOf Lattice) :
    placeDist (g.coarsePlace e) (g.blockPlace e.1) = g.side / 2 := by
  have h := place_blocks g hg (e.1 + unitStep e.2) e.1
  have h1 : euclNorm (unitStep e.2) = 1 := by
    rcases e with ⟨x, i⟩
    fin_cases i <;> norm_num [euclNorm, unitStep, Pi.single_apply]
  rw [add_sub_cancel_left, h1, mul_one] at h
  have h2 : g.blockPlace (e.1 + unitStep e.2) - g.blockPlace e.1 =
      2 • (g.coarsePlace e - g.blockPlace e.1) := by
    unfold StepGrid.blockPlace StepGrid.coarsePlace
    have h3 : edgePlace e = 2 • e.1 + unitStep e.2 := by
      funext i
      simp [edgePlace, two_mul]
    rw [h3, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul]
    funext i
    simp [two_mul]
    abel
  unfold placeDist at h ⊢
  rw [h2] at h
  have hd (a : Lattice) : euclNorm (2 • a) = 2 * euclNorm a := by
    unfold euclNorm
    simp only [two_nsmul, Pi.add_apply, Int.cast_add]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow (2 : ℝ), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  rw [hd] at h
  linarith

theorem lifted_parent (g : StepGrid) (hg : g.IsLawful) (z : Lattice) :
    placeDist (2 • z) (g.blockPlace (g.index z)) ≤ g.side := by
  rw [place_centre]
  exact (IndexSpread.proof g hg z z).2.1

theorem wide_of_centre {G : Type} [AddCommGroup G] (g : StepGrid) (hg : g.IsLawful)
    (T : Periods G) (M : ℕ) (t : ℝ) (Y : G) (z : Lattice)
    (h : placeDist (g.blockPlace z) (g.blockPlace (T.lift Y)) ≤ t*M + 3*g.side) :
    T.proj z ∈ wide g T M t {Y} := by
  classical
  refine Finset.mem_biUnion.mpr ⟨Y, by simp, Finset.mem_image.mpr ⟨z, ?_, rfl⟩⟩
  rw [planeBall_mem_iff, place_blocks g hg] at *
  have hp : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  rw [show t * M / (g.side : ℝ) + 3 = (t*M+3*g.side) / g.side by field_simp]
  exact (le_div_iff₀ hp).mpr (by linarith)

open Classical in
/-- A site within the compulsory cutoff radius has its block inside the buffered mark support. -/
theorem near_mark_parent {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : X.g.side ≤ X.M)
    (m : Finset (Mark G G')) (x : G) (h : X.Near m 20 (X.T.sitePlace x)) :
    ∃ k ∈ m, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 30
      (X.place (StepOn.markLabel k)) := by
  obtain ⟨k, hk, hdist⟩ := h
  have hM' : (0 : ℝ) < X.M := by exact_mod_cast lt_of_lt_of_le hg.side_pos hM
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hi : X.T.placeDist (X.T.sitePlace x) (markPlace X.g X.T X.T' k) < 21 * X.M := by
    exact lt_of_le_of_lt hdist (by linarith)
  let _ : Nonempty {p : Lattice // X.T.proj p = 0} := ⟨⟨0, map_zero _⟩⟩
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (f := fun p : {p : Lattice // X.T.proj p = 0} =>
    euclNorm (X.T.sitePlace x - markPlace X.g X.T X.T' k + 2 • (p : Lattice))/2)
    (by exact hi)
  let z := X.T.lift x + p.val
  have hz : X.T.proj z = x := by simp [z, X.T.proj_lift, p.property]
  have hp' : placeDist (2 • z) (markPlace X.g X.T X.T' k) < 21 * X.M := by
    unfold placeDist
    convert hp using 2
    simp [z, Periods.sitePlace]
    abel
  refine ⟨k, hk, ?_⟩
  rw [← hz, blockOf_proj X.g X.T X.T' hg hc]
  rcases k with e | ⟨Y | f⟩
  · let Y := X.T.blockOf X.g X.T' e.1
    have hY : Y ∈ X.place (StepOn.markLabel (Sum.inl e)) := by
      simp [Y, StepOn.markLabel, StepOn.place]
    -- Use the lift of the block index of the base of the marked bond.
    have hdist' : placeDist (X.g.blockPlace (X.g.index z))
        (X.g.blockPlace (X.g.index (X.T.lift e.1))) ≤ 30 * X.M + 3 * X.g.side := by
      have h1 := place_triangle (X.g.blockPlace (X.g.index z)) (2 • z)
        (edgePlace (X.T.lift e.1, e.2))
      have h2 := place_triangle (edgePlace (X.T.lift e.1, e.2)) (2 • X.T.lift e.1)
        (X.g.blockPlace (X.g.index (X.T.lift e.1)))
      have h3 := place_triangle (X.g.blockPlace (X.g.index z))
        (edgePlace (X.T.lift e.1, e.2)) (X.g.blockPlace (X.g.index (X.T.lift e.1)))
      rw [place_symm (X.g.blockPlace (X.g.index z)) (2 • z)] at h1
      rw [place_bond_base] at h2
      have h4 := lifted_parent X.g hg z
      have h5 := lifted_parent X.g hg (X.T.lift e.1)
      change placeDist (2 • z) (edgePlace (X.T.lift e.1, e.2)) < 21 * X.M at hp'
      linarith
    -- Use the period translation of the chosen block lift.
    have hπ : X.T'.proj (X.g.index (X.T.lift e.1)) = Y := rfl
    let v := X.g.index z + (X.T'.lift Y - X.g.index (X.T.lift e.1))
    have hv : X.T'.proj v = X.T'.proj (X.g.index z) := by
      simp [v, hπ, X.T'.proj_lift, map_sub]
    have hdist'' : placeDist (X.g.blockPlace v) (X.g.blockPlace (X.T'.lift Y)) ≤
        30 * X.M + 3 * X.g.side := by
      rw [place_blocks X.g hg] at hdist' ⊢
      convert hdist' using 2
      dsimp [v]
      abel
    rw [← hv]
    exact wide_mono X.g X.T' X.M le_rfl (Finset.singleton_subset_iff.mpr hY)
      (wide_of_centre X.g hg X.T' X.M 30 Y v hdist'')
  · have hY : Y ∈ X.place (StepOn.markLabel (Sum.inr (Sum.inl Y))) := by
      simp [StepOn.markLabel, StepOn.place]
    have hdist' : placeDist (X.g.blockPlace (X.g.index z)) (X.g.blockPlace (X.T'.lift Y)) ≤
        30 * X.M + 3 * X.g.side := by
      have ht := place_triangle (X.g.blockPlace (X.g.index z)) (2 • z)
        (X.g.blockPlace (X.T'.lift Y))
      rw [place_symm (X.g.blockPlace (X.g.index z)) (2 • z)] at ht
      have h4 := lifted_parent X.g hg z
      change placeDist (2 • z) (X.g.blockPlace (X.T'.lift Y)) < 21 * X.M at hp'
      linarith
    exact wide_mono X.g X.T' X.M le_rfl (Finset.singleton_subset_iff.mpr hY)
      (wide_of_centre X.g hg X.T' X.M 30 Y (X.g.index z) hdist')
  · have hY : f.1 ∈ X.place (StepOn.markLabel (Sum.inr (Sum.inr f))) := by
      simp [StepOn.markLabel, StepOn.place]
    let e : EdgeOf Lattice := (X.T'.lift f.1, f.2)
    have hdist' : placeDist (X.g.blockPlace (X.g.index z)) (X.g.blockPlace (X.T'.lift f.1)) ≤
        30 * X.M + 3 * X.g.side := by
      have h1 := place_triangle (X.g.blockPlace (X.g.index z)) (2 • z) (X.g.coarsePlace e)
      have h2 := place_triangle (X.g.blockPlace (X.g.index z)) (X.g.coarsePlace e)
        (X.g.blockPlace (X.T'.lift f.1))
      rw [place_symm (X.g.blockPlace (X.g.index z)) (2 • z)] at h1
      have h3 := place_coarse_base X.g hg e
      have h4 := lifted_parent X.g hg z
      change placeDist (2 • z) (X.g.coarsePlace e) < 21 * X.M at hp'
      change placeDist (X.g.coarsePlace e) (X.g.blockPlace (X.T'.lift f.1)) = X.g.side / 2 at h3
      linarith
    exact wide_mono X.g X.T' X.M le_rfl (Finset.singleton_subset_iff.mpr hY)
      (wide_of_centre X.g hg X.T' X.M 30 f.1 (X.g.index z) hdist')

end SigmaModel.IntegralBase




