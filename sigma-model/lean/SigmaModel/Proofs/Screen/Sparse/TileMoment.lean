module

public import SigmaModel.Proofs.Screen.Sparse.TileTransport
public import SigmaModel.Proofs.Loc.Tiles.TileMoment
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Statements.Screen.Sparse

/-!
# One translated tiling in ScreenSparseTraceProduct (L6134–L6141)

Padding the nonnegative trace tests by one permits a fixed cube in
each translated tiling, controlled by the twelfth moment.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenSparse

open CostTuples

theorem traceTest_bounds {n L J t w : ℕ} {K β : ℝ} {B : ℕ → ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hs : IsScreenScaleData n L J K β B)
    (j : ℕ) (hj : j ≤ J) (a : Site t w) :
    Measurable (screenTraceTest (n := n) L (L ^ J) j β (B j) a) ∧
    ∀ q : Config (Site t w) n, 0 ≤ screenTraceTest L (L ^ J) j β (B j) a q ∧
      screenTraceTest L (L ^ J) j β (B j) a q ≤ β := by
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hs.1
  have hB := (hs.2.2 j hj).1
  have hℓ : 0 < L ^ j := pow_pos (by omega) _
  have hh : 0 < (L : ℝ) ^ j / B j := by positivity
  have h := (FormCalc.TraceRatioBounds.proof n t w (by omega) β hβ a (L ^ j) hℓ).1 _ hh
  have hd : 1 ≤ screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) := by
    unfold screenLog
    linarith [le_max_left 0 (Real.log ((L ^ J : ℕ) / (L : ℝ) ^ j))]
  unfold screenTraceTest
  refine ⟨(h.1.const_mul β).div_const _, ?_⟩
  intro q
  refine ⟨div_nonneg (mul_nonneg hβ.le (h.2.1 q).1) (by linarith), ?_⟩
  apply (div_le_iff₀ (by linarith : 0 < screenLog (L ^ J : ℕ) ((L : ℝ) ^ j))).mpr
  exact (mul_le_of_le_one_right hβ.le (h.2.1 q).2).trans
    (le_mul_of_one_le_right hβ.le hd)

private theorem norm_cube_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) {K : ℝ} (hK : 0 ≤ K) (h : eLpNorm f 12 μ ≤ ENNReal.ofReal K) :
    (eLpNorm (fun x => (1 + f x) ^ 3) 4 μ).toReal ≤ (1 + K) ^ 3 := by
  have hn : eLpNorm (fun x => 1 + f x) 12 μ ≤ ENNReal.ofReal (1 + K) := by
    calc
      _ ≤ eLpNorm (fun _ : Ω => (1 : ℝ)) 12 μ + eLpNorm f 12 μ :=
        eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 12)
      _ ≤ ENNReal.ofReal (1 + K) := by
        rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ),
          ENNReal.ofReal_add zero_le_one hK]
        simpa using add_le_add_left h 1
  have he := eLpNorm_norm_rpow (p := (4 : ℝ≥0∞)) (μ := μ)
    (fun x => 1 + f x) (measurable_const.add hf).aestronglyMeasurable
    (show (0 : ℝ) < 3 by norm_num)
  have hx (x : Ω) : ‖1 + f x‖ ^ (3 : ℝ) = (1 + f x) ^ (3 : ℕ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h0 x])]
    exact Real.rpow_natCast _ 3
  simp_rw [hx] at he
  rw [show (4 : ℝ≥0∞) * ENNReal.ofReal 3 = 12 by norm_num,
    show (3 : ℝ) = (3 : ℕ) by norm_num, ENNReal.rpow_natCast] at he
  rw [he]
  have hpow := pow_le_pow_left' hn 3
  rw [← ENNReal.ofReal_pow (by positivity)] at hpow
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- The tile estimate with an arbitrary finite index set of distinct tile addresses. -/
private theorem tileMoment_reindex {n a b W : ℕ} [NeZero a] [NeZero b] [NeZero W]
    (hn : 3 ≤ n) {β p : ℝ} (hβ : 0 < β) (hp : IsPressure n β p) (hW : 2 ≤ W)
    (o : Site (2 * a * W) (2 * b * W)) {ι : Type*} (I : Finset ι)
    (z : ι → Site (2 * a) (2 * b)) (hz : Set.InjOn z (↑I : Set ι))
    (F : ι → LocTileTest W n) (hF : ∀ i ∈ I, (F i).IsAdmissible) :
    (∫ q, ∏ i ∈ I, F i (locTileView W
      (o + (((W * (z i).1.val : ℕ) : ZMod (2 * a * W)),
          ((W * (z i).2.val : ℕ) : ZMod (2 * b * W)))) false false q)
      ∂torusLaw β (2 * a * W) (2 * b * W) n) ≤
      ∏ i ∈ I, Real.exp (excess n β p (2 * W) (2 * W) / 4) *
        (eLpNorm (fun q => F i (locTileView W 0 false false q)) 4
          (torusLaw β (2 * W) (2 * W) n)).toReal := by
  classical
  let F' (v : Site (2 * a) (2 * b)) : LocTileTest W n :=
    if h : ∃ i ∈ I, z i = v then F h.choose else fun _ => 1
  have he (i : ι) (hi : i ∈ I) : F' (z i) = F i := by
    have h : ∃ j ∈ I, z j = z i := ⟨i, hi, rfl⟩
    have hh := h.choose_spec
    simp only [F', dite_eq_left h, hz hh.1 hi hh.2]
  have had (v : Site (2 * a) (2 * b)) (hv : v ∈ I.image z) : (F' v).IsAdmissible := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    rw [he i hi]
    exact hF i hi
  have h := LocTileMoment.proof n hn β p hβ hp a b W hW o (I.image z) F' had
  dsimp only at h
  simp_rw [Finset.prod_image hz] at h
  have hl (q : Config (Site (2 * a * W) (2 * b * W)) n) :
      (∏ i ∈ I, F' (z i) (locTileView W
        (o + (((W * (z i).1.val : ℕ) : ZMod (2 * a * W)),
          ((W * (z i).2.val : ℕ) : ZMod (2 * b * W)))) false false q)) =
      ∏ i ∈ I, F i (locTileView W (o + (((W * (z i).1.val : ℕ) : ZMod (2 * a * W)),
          ((W * (z i).2.val : ℕ) : ZMod (2 * b * W))))
        false false q) := Finset.prod_congr rfl fun i hi => by rw [he i hi]
  change (∫ q, ∏ i ∈ I, F' (z i) (locTileView W
    (o + (((W * (z i).1.val : ℕ) : ZMod (2 * a * W)),
          ((W * (z i).2.val : ℕ) : ZMod (2 * b * W)))) false false q) ∂_) ≤ _ at h
  simp_rw [hl] at h
  exact h.trans_eq (Finset.prod_congr rfl fun i hi => by rw [he i hi])

/-- One translate: cubes of the padded trace tests are bounded uniformly
whenever their collars fit into distinct tiles. -/
theorem placed_cube_bound {n L J a b : ℕ} [NeZero a] [NeZero b]
    {K β p : ℝ} {B : ℕ → ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hK : 0 < K)
    (hs : IsScreenScaleData n L J K β B) (hp : IsPressure n β p)
    (W : ℕ) [NeZero W] (hW : 2 ≤ W)
    (hex : excess n β p (2 * W) (2 * W) ≤ K)
    (hm : ∀ j ≤ J, ∀ c : Site (2 * W) (2 * W),
      eLpNorm (screenTraceTest L (L ^ J) j β (B j) c) 12
        (torusLaw β (2 * W) (2 * W) n) ≤ ENNReal.ofReal K)
    (o : Site (2 * a * W) (2 * b * W))
    (I : Finset (Site (2 * a * W) (2 * b * W) × ℕ))
    (z : Site (2 * a * W) (2 * b * W) × ℕ → Site (2 * a) (2 * b))
    (r : Site (2 * a * W) (2 * b * W) × ℕ → ℕ × ℕ)
    (hz : Set.InjOn z (↑I : Set (Site (2 * a * W) (2 * b * W) × ℕ)))
    (hfit : ∀ i ∈ I, i.2 ≤ J ∧
      (0 < (r i).1 ∧ (r i).1 + L ^ i.2 < W) ∧
      (0 < (r i).2 ∧ (r i).2 + L ^ i.2 < W) ∧
      i.1 = rectCorner (rectCorner o (W * (z i).1.val) (W * (z i).2.val)) (r i).1 (r i).2) :
    (∫ q, ∏ i ∈ I, (1 + screenTraceTest L (L ^ J) i.2 β (B i.2) i.1 q) ^ 3
      ∂torusLaw β (2 * a * W) (2 * b * W) n) ≤
      (Real.exp (K / 4) * (1 + K) ^ 3) ^ I.card := by
  classical
  have hW0 : 0 < W := by omega
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hs.1
  have ht : W ≤ 2 * a * W := by
    have ha : 0 < a := NeZero.pos _
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hw : W ≤ 2 * b * W := by
    have hb : 0 < b := NeZero.pos _
    exact Nat.le_mul_of_pos_left _ (by omega)
  let : NeZero (2 * W) := ⟨by omega⟩
  let : IsProbabilityMeasure (torusLaw β (2 * W) (2 * W) n) :=
    isProbabilityMeasure_torusLaw (by omega) β _ _
  let F (i : Site (2 * a * W) (2 * b * W) × ℕ) : LocTileTest W n := fun q =>
    (1 + β * tileChildTest hW0 β ((L : ℝ) ^ i.2 / B i.2) (L ^ i.2) (r i).1 (r i).2 q /
      screenLog (L ^ J : ℕ) ((L : ℝ) ^ i.2)) ^ 3
  have hF (i) (hi : i ∈ I) : (F i).IsAdmissible := by
    have hB := (hs.2.2 i.2 (hfit i hi).1).1
    have hh : 0 < (L : ℝ) ^ i.2 / B i.2 := by positivity
    have hv : 0 < L ^ i.2 := pow_pos (by omega) _
    have h := tileChildTest_admissible FormCalc.TraceRatioBounds.proof hW0
      (by omega : 2 ≤ n) hβ hh hv (r i).1 (r i).2
    have hd : 1 ≤ screenLog (L ^ J : ℕ) ((L : ℝ) ^ i.2) := by
      unfold screenLog
      linarith [le_max_left 0 (Real.log ((L ^ J : ℕ) / (L : ℝ) ^ i.2))]
    obtain ⟨M, hM⟩ := h.2
    refine ⟨(measurable_const.add ((h.1.const_mul β).div_const _)).pow_const _,
      (1 + β * M / screenLog (L ^ J : ℕ) ((L : ℝ) ^ i.2)) ^ 3, fun q => ?_⟩
    have hnon : 0 ≤ 1 + β * tileChildTest hW0 β ((L : ℝ) ^ i.2 / B i.2)
        (L ^ i.2) (r i).1 (r i).2 q / screenLog (L ^ J : ℕ) ((L : ℝ) ^ i.2) :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg hβ.le (hM q).1) (by linarith))
    exact ⟨pow_nonneg hnon _, pow_le_pow_left₀ hnon
        (add_le_add_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hM q).2 hβ.le) (zero_le_one.trans hd)) 1) 3⟩
  have h := tileMoment_reindex hn hβ hp hW o I z hz F hF
  have hlarge (q : Config (Site (2 * a * W) (2 * b * W)) n) :
      (∏ i ∈ I, F i (locTileView W
        (rectCorner o (W * (z i).1.val) (W * (z i).2.val)) false false q)) =
      ∏ i ∈ I, (1 + screenTraceTest L (L ^ J) i.2 β (B i.2) i.1 q) ^ 3 := by
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨_, hr₁, hr₂, he⟩ := hfit i hi
    dsimp only [F, screenTraceTest]
    rw [tileChildTest_rect hW0 ht hw _ _ _ _ _ hr₁ hr₂, ← he]
  have hsmall (i) (hi : i ∈ I) :
      (eLpNorm (fun q => F i (locTileView W 0 false false q)) 4
        (torusLaw β (2 * W) (2 * W) n)).toReal ≤ (1 + K) ^ 3 := by
    obtain ⟨hj, hr₁, hr₂, _⟩ := hfit i hi
    let c : Site (2 * W) (2 * W) := squareCorner 0 (r i).1 (r i).2
    have he (q : Config (Site (2 * W) (2 * W)) n) :
        F i (locTileView W 0 false false q) =
          (1 + screenTraceTest L (L ^ J) i.2 β (B i.2) c q) ^ 3 := by
      dsimp only [F, screenTraceTest, c]
      rw [tileChildTest_eq hW0 (by omega : W ≤ 2 * W) _ _ _ _ _ hr₁ hr₂]
    simp_rw [he]
    have hb := traceTest_bounds hn hL hs i.2 hj c
    exact norm_cube_bound _ _ hb.1 (fun q => (hb.2 q).1) hK.le (hm i.2 hj c)
  change (∫ q, ∏ i ∈ I, F i (locTileView W
    (rectCorner o (W * (z i).1.val) (W * (z i).2.val)) false false q) ∂_) ≤ _ at h
  simp_rw [hlarge] at h
  refine h.trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
    (fun i hi => mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hsmall i hi)
      ENNReal.toReal_nonneg (Real.exp_pos _).le)

end SigmaModel.ScreenSparse
