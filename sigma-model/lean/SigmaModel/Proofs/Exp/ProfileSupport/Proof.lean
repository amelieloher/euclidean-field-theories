module

public import SigmaModel.Statements.Exp.ProductStages
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SigmaModel.Proofs.Obs.EdgeLift.Forms
import SigmaModel.Proofs.Obs.Grid.Geometry
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Loc.Score.GoodGeometry

/-!
# FullProfileSupport

The full profile bounds the parent chord at free sites and forces the mean choice in far
blocks (L763–L767, L1313–L1317, L1435, L1494–L1501). The path bound from regularity
applies to every site of a block. A weighted triangle inequality then controls the mean.
-/

public section

open scoped Matrix BigOperators

namespace SigmaModel

namespace FullProfileSupport

private theorem placeDist_le {G : Type} [AddCommGroup G] (T : Periods G)
    (a b p : Lattice) (hp : T.proj p = 0) :
    T.placeDist a b ≤ euclNorm (a - b + 2 • p) / 2 := by
  unfold Periods.placeDist
  refine ciInf_le (f := fun z : {z : Lattice // T.proj z = 0} =>
    euclNorm (a - b + 2 • (z : Lattice)) / 2) ?_ ⟨p, hp⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact div_nonneg (ObsTorus.euclNorm_nonneg _) (by norm_num)

private theorem placeDist_shifted {G : Type} [AddCommGroup G] (T : Periods G)
    (a b p q : Lattice) (hp : T.proj p = 0) (hq : T.proj q = 0) :
    T.placeDist (a + 2 • p) (b + 2 • q) ≤ euclNorm (a - b) / 2 := by
  calc
    _ ≤ euclNorm ((a + 2 • p) - (b + 2 • q) + 2 • (q - p)) / 2 :=
      placeDist_le T _ _ _ (by rw [map_sub, hp, hq, sub_self])
    _ = _ := by rw [show (a + 2 • p) - (b + 2 • q) + 2 • (q - p) = a - b by abel]

private theorem block_radius {g : StepGrid} (hg : g.IsLawful)
    {k : Lattice} (hk : k ∈ g.block) :
    euclNorm (2 • k - g.twiceCentre) ≤ 2 * (g.side : ℝ) := by
  have hi := (ObsGrid.mem_block_iff_index hg k).mp hk
  have hd := (IndexSpread.proof g hg k k).2.1
  rw [hi] at hd
  have hc (i : Fin 2) : (((2 • k - g.twiceCentre : Lattice) i : ℤ) : ℝ) =
      2 * ((k i : ℝ) - g.centre 0 i) := by
    simp [StepGrid.centre, Pi.sub_apply]
    ring
  have hlen : euclNorm (2 • k - g.twiceCentre) = 2 * g.centreDist k 0 := by
    unfold euclNorm StepGrid.centreDist
    rw [hc 0, hc 1, show ∀ a b : ℝ, (2 * a) ^ 2 + (2 * b) ^ 2 = 4 * (a ^ 2 + b ^ 2)
      from fun a b => by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

private theorem block_places {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') {g : StepGrid} (hg : g.IsLawful)
    (Y : G') {k j : Lattice} (hk : k ∈ g.block) (hj : j ∈ g.block) (i : Fin 2) :
    let site := T.sitePlace (T.siteOf g T' Y k)
    let bond := T.bondPlace (T.siteOf g T' Y j, i)
    let center := g.blockPlace (T'.lift Y)
    T.placeDist site center ≤ g.side ∧
      T.placeDist site bond ≤ 2 * (g.side : ℝ) + 1 ∧
      T.placeDist center bond ≤ (g.side : ℝ) + 1 := by
  dsimp only
  let z := g.mat *ᵥ T'.lift Y
  let a := 2 • (z + k)
  let b := 2 • (z + j) + unitStep i
  let c := g.twiceCentre + 2 • z
  let p := T.lift (T.proj (z + k)) - (z + k)
  let q := T.lift (T.proj (z + j)) - (z + j)
  have hp : T.proj p = 0 := by simp [p, T.proj_lift]
  have hq : T.proj q = 0 := by simp [q, T.proj_lift]
  have ha : T.sitePlace (T.siteOf g T' Y k) = a + 2 • p := by
    change 2 • T.lift (T.proj (z + k)) = _
    dsimp [a, p]
    abel
  have hb : T.bondPlace (T.siteOf g T' Y j, i) = b + 2 • q := by
    have he : T.bondPlace (T.siteOf g T' Y j, i) =
        2 • T.lift (T.proj (z + j)) + unitStep i := by
      funext μ
      simp [Periods.bondPlace, Periods.siteOf, edgePlace, z]
    rw [he]
    dsimp [b, q]
    abel
  have hc : g.blockPlace (T'.lift Y) = c + 2 • (0 : Lattice) := by
    funext μ
    simp [StepGrid.blockPlace, c, z]
  have hunit : euclNorm (unitStep i) ≤ 1 := by
    simpa [ObsLoads.stepNorm_unit] using ObsLoads.euclNorm_le_stepNorm (unitStep i)
  have hac : a - c = 2 • k - g.twiceCentre := by dsimp [a, c]; abel
  have hcb : c - b = -(2 • j - g.twiceCentre) + -(unitStep i) := by dsimp [c, b]; abel
  have hab : a - b = (a - c) + (c - b) := by abel
  have hac_le : euclNorm (a - c) ≤ 2 * (g.side : ℝ) := by
    rw [hac]
    exact block_radius hg hk
  have hcb_le : euclNorm (c - b) ≤ 2 * (g.side : ℝ) + 1 := by
    rw [hcb]
    have h := ObsTorus.euclNorm_add_le (-(2 • j - g.twiceCentre)) (-(unitStep i))
    rw [ObsTorus.euclNorm_neg, ObsTorus.euclNorm_neg] at h
    linarith [block_radius hg hj]
  rw [ha, hb, hc]
  have hd₁ := placeDist_shifted T a c p 0 hp (map_zero _)
  have hd₂ := placeDist_shifted T a b p q hp hq
  have hd₃ := placeDist_shifted T c b 0 q (map_zero _) hq
  have ht := ObsTorus.euclNorm_add_le (a - c) (c - b)
  rw [← hab] at ht
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem cutoff_one {a b s : ℝ} (hab : a < b) (hs : s ≤ a) :
    Bg.descendingCutoff a b s = 1 := by
  unfold Bg.descendingCutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr hab.le)), sub_zero]

private theorem chord_lt_of_cutoff_ne_zero {a b d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : Bg.descendingCutoff (a ^ 2) (b ^ 2) (d ^ 2) ≠ 0) : d < b := by
  by_contra! hd'
  have hab' : a ^ 2 < b ^ 2 := (sq_lt_sq₀ ha (ha.trans hab.le)).2 hab
  have hx : 1 ≤ (d ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) := by
    apply (le_div_iff₀ (sub_pos.mpr hab')).2
    have hsq : b ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (ha.trans hab.le) hd' 2
    linarith
  exact h (by simp [Bg.descendingCutoff, Real.smoothTransition.one_of_one_le hx])

section Tests

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']
  {X : StepOn 𝕜 n G G'} {s : StepState n G G'}
  {act : Finset (EdgeOf G)} {A : G' → Option Lattice}

private theorem nonzero_fine_profile (h : X.allTests s act A ≠ 0)
    (e : EdgeOf G) (he : e ∈ X.edges s.B) (hm : Sum.inl e ∉ s.m) (hu : 0 < X.u) :
    ‖X.T.diff s.q e‖ < X.u / 2 := by
  classical
  unfold StepOn.allTests at h
  have he' := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1 e he
  rw [ite_eq_right hm] at he'
  exact chord_lt_of_cutoff_ne_zero (by positivity) (by linarith) he'

private theorem nonzero_block_profiles (h : X.allTests s act A ≠ 0)
    (Y : G') (hY : Y ∈ s.B) :
    X.choiceWeight A s.q Y ≠ 0 ∧
      (Sum.inr (Sum.inl Y) ∉ s.m → 0 < X.W * X.u →
        ‖(s.V Y : Amb n) - X.chosen A s.q Y‖ < 2 * X.W * X.u) := by
  classical
  unfold StepOn.allTests at h
  have hY' := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2 Y hY
  refine ⟨(mul_ne_zero_iff.mp hY').2, fun hm hWu => ?_⟩
  have hb := (mul_ne_zero_iff.mp hY').1
  rw [ite_eq_right hm] at hb
  exact chord_lt_of_cutoff_ne_zero hWu.le (by linarith) hb

end Tests

private theorem block_diameter {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {n : ℕ} (f : Lattice → Amb n) {u : ℝ} (hu : 0 ≤ u)
    (hshort : ∀ a ∈ g.block, ∀ i, a + unitStep i ∈ g.block →
      ‖f (a + unitStep i) - f a‖ ≤ u) {k j : Lattice} (hk : k ∈ g.block) (hj : j ∈ g.block) :
    ‖f j - f k‖ ≤ A 0 * g.side * u := by
  obtain ⟨m, v, hm, h₀, h₁, hv, hs⟩ := hg.path k hk j hj
  have hforward (a b : Lattice) (ha : a ∈ g.block) (hb : b ∈ g.block)
      (i : Fin 2) (h : b - a = unitStep i) : ‖f b - f a‖ ≤ u := by
    have e : a + unitStep i = b := by rw [← h]; abel
    simpa only [e] using hshort a ha i (e.symm ▸ hb)
  have hback (a b : Lattice) (ha : a ∈ g.block) (hb : b ∈ g.block)
      (i : Fin 2) (h : b - a = -unitStep i) : ‖f b - f a‖ ≤ u := by
    rw [norm_sub_rev]
    exact hforward b a hb ha i (by rw [← neg_sub, h, neg_neg])
  have hstep (r : ℕ) (hr : r < m) : dist (f (v r)) (f (v (r + 1))) ≤ u := by
    rw [dist_eq_norm_sub, norm_sub_rev]
    have ha := hv r hr.le
    have hb := hv (r + 1) hr
    rcases (ObsEdgeLift.stepNorm_eq_one _).mp (hs r hr) with h | h | h | h
    · exact hforward _ _ ha hb 0 h
    · exact hback _ _ ha hb 0 h
    · exact hforward _ _ ha hb 1 h
    · exact hback _ _ ha hb 1 h
  have ht := dist_le_range_sum_dist (f ∘ v) m
  simp only [Function.comp_apply, h₀, h₁, dist_eq_norm_sub] at ht
  rw [norm_sub_rev] at ht
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm hu))
  calc
    _ ≤ ∑ _r ∈ Finset.range m, u := by
      apply Finset.sum_le_sum
      intro r hr
      simpa only [dist_eq_norm_sub] using hstep r (Finset.mem_range.mp hr)
    _ = _ := by simp

private theorem normalized_mean_distance {n : ℕ} (v z : Amb n) {D : ℝ}
    (hz : ‖z‖ = 1) (hv : ‖v - z‖ ≤ D) (hD : D ≤ 1 / 4) :
    3 / 4 ≤ ‖v‖ ∧ ‖‖v‖⁻¹ • v - z‖ ≤ 2 * D := by
  have ha := abs_norm_sub_norm_le v z
  rw [hz] at ha
  have hlow : 3 / 4 ≤ ‖v‖ := by linarith [(abs_le.mp ha).1]
  have hpos : 0 < ‖v‖ := by linarith
  have hdiff : ‖‖v‖⁻¹ • v - v‖ = |‖v‖ - 1| := by
    rw [show ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    calc
      _ = |‖v‖⁻¹ - 1| * |‖v‖| := by rw [abs_of_nonneg hpos.le]
      _ = _ := by
        rw [← abs_mul, sub_mul, inv_mul_cancel₀ hpos.ne', one_mul, abs_sub_comm]
  refine ⟨hlow, ?_⟩
  have h := norm_add_le (‖v‖⁻¹ • v - v) (v - z)
  rw [sub_add_sub_cancel, hdiff] at h
  linarith

private theorem scales {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L) (P : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ k : ℕ,
      5 * L ≤ stepM n L H k ∧ 0 < stepU n L H P k ∧ stepU n L H P k ≤ ε := by
  obtain ⟨H₁, h₁⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (5 * (L : ℝ) + 1))
  obtain ⟨H₂, h₂⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop P (by norm_num : (0 : ℝ) < 1 / 2)).bound hε)
  refine ⟨max 2 (max H₁ H₂), fun H hH k => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL')) (by positivity)
  have hHk : H ≤ stepH n L H k := le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg _))
  have h₂H : 2 ≤ H := (le_max_left _ _).trans hH
  have hpos : 0 < stepH n L H k := by linarith
  have hlog := h₁ _ ((le_max_left _ _).trans ((le_max_right _ _).trans (hH.trans hHk)))
  have hlog₁ : 1 ≤ Real.log (stepH n L H k) := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hu : 0 < stepU n L H P k :=
    div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.sqrt_pos.2 hpos)
  refine ⟨?_, hu, ?_⟩
  · have hc := Nat.le_ceil (Real.log (stepH n L H k) ^ 2)
    have hs := mul_le_mul_of_nonneg_left hlog₁ (by linarith : 0 ≤ Real.log (stepH n L H k))
    have he : (5 : ℝ) * L ≤ (stepM n L H k : ℝ) := by unfold stepM; nlinarith
    exact_mod_cast he
  · have hh := h₂ _ ((le_max_right _ _).trans ((le_max_right _ _).trans (hH.trans hHk)))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.sqrt_eq_rpow] at hh
    exact (div_le_iff₀ (Real.sqrt_pos.2 hpos)).2 hh

section Blocks

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']
  {X : StepOn 𝕜 n G G'} {s : StepState n G G'}

private theorem site_mem {Y : G'} (hY : Y ∈ s.B) {j : Lattice} (hj : j ∈ X.g.block) :
    X.T.siteOf X.g X.T' Y j ∈ X.sites s.B := by
  classical
  exact Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩

private theorem tip_site {Y : G'} (j : Lattice) (i : Fin 2) :
    X.T.tip (X.T.siteOf X.g X.T' Y j, i) = X.T.siteOf X.g X.T' Y (j + unitStep i) := by
  change X.T.proj (X.g.mat *ᵥ X.T'.lift Y + j) + X.T.proj (unitStep i) = _
  rw [← map_add, add_assoc]
  rfl

private theorem unmarked_at_free (hg : X.g.IsLawful) (hM : X.g.side ≤ X.M)
    {Y : G'} {k : Lattice} (hk : k ∈ X.g.block)
    (hf : X.T.siteOf X.g X.T' Y k ∈ X.free s.B s.m) :
    Sum.inr (Sum.inl Y) ∉ s.m ∧
      ∀ j ∈ X.g.block, ∀ i, Sum.inl (X.T.siteOf X.g X.T' Y j, i) ∉ s.m := by
  classical
  have hfree := (Finset.mem_filter.mp hf).2
  have hM' : (X.g.side : ℝ) ≤ X.M := by exact_mod_cast hM
  have h1 : (1 : ℝ) ≤ X.M := by exact_mod_cast (hg.side_pos.trans_le hM)
  constructor
  · intro hm
    refine hfree ⟨_, hm, ?_⟩
    have h := (block_places X.T X.T' hg Y hk hk 0).1
    change X.T.placeDist (X.T.sitePlace (X.T.siteOf X.g X.T' Y k))
      (X.g.blockPlace (X.T'.lift Y)) ≤ 3 * (X.M : ℝ)
    linarith
  · intro j hj i hm
    refine hfree ⟨_, hm, ?_⟩
    have h := (block_places X.T X.T' hg Y hk hj i).2.1
    change X.T.placeDist (X.T.sitePlace (X.T.siteOf X.g X.T' Y k))
      (X.T.bondPlace (X.T.siteOf X.g X.T' Y j, i)) ≤ 3 * (X.M : ℝ)
    linarith

private theorem unmarked_in_far (hg : X.g.IsLawful) (hM : X.g.side ≤ X.M)
    {Y : G'} (hfar : ¬ X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y))) :
    ∀ j ∈ X.g.block, ∀ i, Sum.inl (X.T.siteOf X.g X.T' Y j, i) ∉ s.m := by
  intro j hj i hm
  refine hfar ⟨_, hm, ?_⟩
  have hM' : (X.g.side : ℝ) ≤ X.M := by exact_mod_cast hM
  have h1 : (1 : ℝ) ≤ X.M := by exact_mod_cast (hg.side_pos.trans_le hM)
  have h := (block_places X.T X.T' hg Y hj hj i).2.2
  change X.T.placeDist (X.g.blockPlace (X.T'.lift Y))
    (X.T.bondPlace (X.T.siteOf X.g X.T' Y j, i)) ≤ 14 * (X.M : ℝ)
  linarith

private theorem profile_diameter {C : ℝ} {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hC : A₀ 0 * X.g.side ≤ C) (hu : 0 < X.u) {Y : G'} (hY : Y ∈ s.B)
    {act : Finset (EdgeOf G)} {A : G' → Option Lattice} (ht : X.allTests s act A ≠ 0)
    (hm : ∀ j ∈ X.g.block, ∀ i, Sum.inl (X.T.siteOf X.g X.T' Y j, i) ∉ s.m)
    {k j : Lattice} (hk : k ∈ X.g.block) (hj : j ∈ X.g.block) :
    ‖(s.q (X.T.siteOf X.g X.T' Y j) : Amb n) - s.q (X.T.siteOf X.g X.T' Y k)‖ ≤ C * X.u := by
  classical
  have hshort (a : Lattice) (ha : a ∈ X.g.block) (i : Fin 2)
      (hi : a + unitStep i ∈ X.g.block) :
      ‖(s.q (X.T.siteOf X.g X.T' Y (a + unitStep i)) : Amb n) -
        s.q (X.T.siteOf X.g X.T' Y a)‖ ≤ X.u := by
    let e : EdgeOf G := (X.T.siteOf X.g X.T' Y a, i)
    have he : e ∈ X.edges s.B := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨site_mem hY ha, Finset.mem_univ _⟩, ?_⟩
      rw [tip_site]
      exact site_mem hY hi
    have hs := nonzero_fine_profile ht e he (hm a ha i) hu
    change ‖(s.q (X.T.tip e) : Amb n) - s.q e.1‖ < X.u / 2 at hs
    rw [show X.T.tip e = X.T.siteOf X.g X.T' Y (a + unitStep i) from tip_site a i] at hs
    exact hs.le.trans (by linarith)
  exact (block_diameter hg (fun a => (s.q (X.T.siteOf X.g X.T' Y a) : Amb n))
    hu.le hshort hk hj).trans (mul_le_mul_of_nonneg_right hC hu.le)

end Blocks

section Support

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']
  {X : StepOn 𝕜 n G G'} {s : StepState n G G'}
  {act : Finset (EdgeOf G)} {A : G' → Option Lattice}

private theorem block_mean_bounds {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    {Y : G'} {k : Lattice} {D : ℝ} (hD : D ≤ 1 / 4)
    (hdiam : ∀ j ∈ X.g.block,
      ‖(s.q (X.T.siteOf X.g X.T' Y j) : Amb n) - s.q (X.T.siteOf X.g X.T' Y k)‖ ≤ D) :
    let f := fun j => (s.q (X.T.siteOf X.g X.T' Y j) : Amb n)
    let v := X.g.mean f
    3 / 4 ≤ ‖v‖ ∧ ‖‖v‖⁻¹ • v - f k‖ ≤ 2 * D := by
  dsimp only
  have hv := LocScore.blockMean_distance_bound X.g hg _ _ hdiam
  exact normalized_mean_distance _ _ (by simp) hv hD

private theorem selector_one {r : ℝ} (hr : 3 / 4 ≤ r) : selector r = 1 := by
  unfold selector
  rw [ite_eq_right (by linarith : ¬ r ≤ 1 / 2), ite_eq_left hr]

private theorem far_choice {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    {C : ℝ} (hC : A₀ 0 * X.g.side ≤ C) (hu : 0 < X.u) (hD : C * X.u ≤ 1 / 4)
    (hM : X.g.side ≤ X.M) (ht : X.allTests s act A ≠ 0)
    {Y : G'} (hY : Y ∈ s.B) (hfar : ¬ X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y))) :
    A Y = none := by
  have hzero : (0 : Lattice) ∈ X.g.block :=
    (ObsGrid.mem_block_iff_index hg.lawful 0).2 hg.lawful.origin
  have hmean := (block_mean_bounds hg (k := 0) hD fun j hj =>
    profile_diameter hg hC hu hY ht (unmarked_in_far hg.lawful hM hfar) hzero hj).1
  cases hA : A Y with
  | none => rfl
  | some j =>
    exfalso
    apply (nonzero_block_profiles ht Y hY).1
    simp only [StepOn.choiceWeight, hA, selector_one hmean, sub_self, zero_mul]

private theorem parent_chord {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    {C : ℝ} (hC : A₀ 0 * X.g.side ≤ C) (hC₀ : 0 ≤ C) (hu : 0 < X.u)
    (hD : C * X.u ≤ 1 / 4) (hWu : 0 < X.W * X.u) (hM : X.g.side ≤ X.M)
    (hchoice : ∀ Y k, A Y = some k → k ∈ X.g.block) (ht : X.allTests s act A ≠ 0)
    {Y : G'} (hY : Y ∈ s.B) {k : Lattice} (hk : k ∈ X.g.block)
    (hf : X.T.siteOf X.g X.T' Y k ∈ X.free s.B s.m) :
    ‖(s.q (X.T.siteOf X.g X.T' Y k) : Amb n) - s.V Y‖ ≤ (2 * C + 2 * X.W) * X.u := by
  obtain ⟨hb, hm⟩ := unmarked_at_free hg.lawful hM hk hf
  have hdiam (j : Lattice) (hj : j ∈ X.g.block) :=
    profile_diameter hg hC hu hY ht hm hk hj
  have hd : ‖X.chosen A s.q Y - s.q (X.T.siteOf X.g X.T' Y k)‖ ≤ 2 * (C * X.u) := by
    cases hA : A Y with
    | none =>
      simpa only [StepOn.chosen, hA] using (block_mean_bounds hg hD hdiam).2
    | some j =>
      have hj := hdiam j (hchoice Y j hA)
      simp only [StepOn.chosen, hA]
      linarith [mul_nonneg hC₀ hu.le]
  have ho := (nonzero_block_profiles ht Y hY).2 hb hWu
  have h := norm_sub_le
    ((s.q (X.T.siteOf X.g X.T' Y k) : Amb n) - X.chosen A s.q Y)
    ((s.V Y : Amb n) - X.chosen A s.q Y)
  rw [sub_sub_sub_cancel_right] at h
  rw [norm_sub_rev] at hd
  calc
    _ ≤ _ := h
    _ ≤ 2 * (C * X.u) + 2 * X.W * X.u := add_le_add hd ho.le
    _ = _ := by ring

private theorem cap_at_free (hK : 0 < X.Kc * X.u) (hsmall : X.Kc * X.u ≤ 1 / 4)
    {x : G} (h : ‖(s.q x : Amb n) - X.parent s.V x‖ ≤ X.Kc * X.u) :
    X.turnSq s.V s.q x < 1 ∧ X.turnSq s.V s.q x < (2 * X.Kc * X.u) ^ 2 ∧
      X.cutA (X.turnSq s.V s.q x) = 1 := by
  have hk₂ : X.Kc * X.u < 2 * X.Kc * X.u := by linarith
  have hk₂' : 0 ≤ 2 * X.Kc * X.u := hK.le.trans hk₂.le
  refine ⟨?_, (sq_lt_sq₀ (norm_nonneg _) hk₂').2 (h.trans_lt hk₂), ?_⟩
  · have hc := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).2
      (h.trans_lt (hsmall.trans_lt (by norm_num : (1 : ℝ) / 4 < 1)))
    simpa only [StepOn.turnSq, one_pow] using hc
  · exact cutoff_one ((sq_lt_sq₀ hK.le hk₂').2 hk₂) (pow_le_pow_left₀ (norm_nonneg _) h 2)

end Support

end FullProfileSupport

open FullProfileSupport in
theorem FullProfileSupport.proof : FullProfileSupport.Stmt := by
  intro n Cl hn _hCl
  refine ⟨0, 1, 1, ?_⟩
  intro L hL _σ _a
  refine ⟨1, le_rfl, ?_⟩
  intro W hW
  let C : ℝ := max (Cl.A 0) 0 * (5 * (L : ℝ))
  have hC : 0 ≤ C := mul_nonneg (le_max_right _ _) (by positivity)
  refine ⟨1 + 2 * C + 2 * W, by linarith, ?_⟩
  intro Kc hKc
  have hk : 0 < Kc := by linarith
  refine ⟨1, le_rfl, ?_⟩
  intro P _hP
  obtain ⟨H₀, hs⟩ := scales hn hL P (show 0 < 1 / (4 * Kc) by positivity)
  refine ⟨H₀, ?_⟩
  intro H hH k _hk X₀ hR 𝕜 _ G G' _ _ X r δ κ hX hT
  subst X₀
  intro _ s act A hB _hTested hchoices htest
  obtain ⟨Mbound, upos, usmall⟩ := hs H hH k
  obtain ⟨_, _, _, _, hO, _⟩ := hR.kernels
  have hg := hO.grid
  have hside : X.g.side ≤ 5 * L := by
    rcases hR.side with h | h <;> omega
  have hside' : (X.g.side : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast hside
  have hM : X.g.side ≤ X.M := hside.trans (by simpa only [hR.scaleM.1] using Mbound)
  have hu : 0 < X.u := by simpa only [hR.scaleU.1] using upos
  have hu' : X.u ≤ 1 / (4 * Kc) := by simpa only [hR.scaleU.1] using usmall
  have hWu : 0 < X.W * X.u := by
    rw [hR.scaleW]
    exact mul_pos (by linarith) hu
  have hC' : Cl.A 0 * X.g.side ≤ C := calc
    _ ≤ max (Cl.A 0) 0 * X.g.side :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    _ ≤ C := mul_le_mul_of_nonneg_left hside' (le_max_right _ _)
  have hKu : X.Kc * X.u ≤ 1 / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * Kc by positivity)).1 hu'
    rw [hR.scaleK]
    linarith only [h]
  have hD : C * X.u ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right ?_ hu.le).trans hKu
    rw [hR.scaleK]
    linarith
  have hY (Y : G') : Y ∈ s.B := hB.symm ▸ Finset.mem_univ Y
  refine ⟨?_, fun Y => far_choice hg hC' hu hD hM htest (hY Y)⟩
  intro x hx
  let Y := X.T.blockOf X.g X.T' x
  obtain ⟨j, hj, he⟩ := LocScore.blockOffset_exists X.T X.T' hg.lawful hT.coarse x
  change X.T.siteOf X.g X.T' Y j = x at he
  have hc := parent_chord hg hC' hC hu hD hWu hM hchoices htest (hY Y) hj (he.symm ▸ hx)
  rw [he] at hc
  have hk' : 0 < X.Kc * X.u := by rw [hR.scaleK]; exact mul_pos hk hu
  apply cap_at_free hk' hKu
  change ‖(s.q x : Amb n) - s.V Y‖ ≤ X.Kc * X.u
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ hu.le)
  rw [hR.scaleW, hR.scaleK]
  linarith

end SigmaModel
