module

public import SigmaModel.Proofs.Screen.Sparse.TileMoment
public import SigmaModel.Proofs.Screen.Sparse.ShiftGeometry
public import SigmaModel.Proofs.Screen.Sparse.ShiftAverage

/-!
# ScreenSparseTraceProduct, L6134–L6141

Use diagonal tiling translates, the trace-test cubes on the fitted tiles,
and the arithmetic-geometric mean inequality.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenSparse

private theorem offset_coord {b W : ℕ} [NeZero (b * W)] (hW : 0 < W)
    (x o : ZMod (b * W)) :
    (x - o).val / W < b ∧
      x = o + (W * ((x - o).val / W) : ℕ) + ((x - o).val % W : ℕ) := by
  refine ⟨(Nat.div_lt_iff_lt_mul hW).2 (ZMod.val_lt _), ?_⟩
  rw [add_assoc, ← Nat.cast_add, Nat.add_comm, Nat.mod_add_div, ZMod.natCast_zmod_val]
  abel

private def tileAddr {a b W : ℕ} (o x : Site (2 * a * W) (2 * b * W)) :
    Site (2 * a) (2 * b) :=
  (↑((x - o).1.val / W), ↑((x - o).2.val / W))

private def tileOffset {t w : ℕ} (W : ℕ) (o x : Site t w) : ℕ × ℕ :=
  ((x - o).1.val % W, (x - o).2.val % W)

private theorem tile_layout {a b W : ℕ} [NeZero (2 * a * W)] [NeZero (2 * b * W)]
    (hW : 0 < W) (o x : Site (2 * a * W) (2 * b * W)) :
    x = rectCorner (rectCorner o (W * (tileAddr o x).1.val) (W * (tileAddr o x).2.val))
      (tileOffset W o x).1 (tileOffset W o x).2 := by
  obtain ⟨ha, he₁⟩ := offset_coord hW x.1 o.1
  obtain ⟨hb, he₂⟩ := offset_coord hW x.2 o.2
  apply Prod.ext
  · simpa [rectCorner, tileAddr, tileOffset, ZMod.val_natCast_of_lt ha] using he₁
  · simpa [rectCorner, tileAddr, tileOffset, ZMod.val_natCast_of_lt hb] using he₂

private theorem coord_distance {t W : ℕ} [NeZero t] (x : ZMod t) (p q : ℕ)
    (hp : p < W) (hq : q < W) :
    (x + (p : ZMod t) - (x + (q : ZMod t))).valMinAbs.natAbs < W := by
  let d := x + (p : ZMod t) - (x + (q : ZMod t))
  have hd : (d.valMinAbs : ZMod t) = ((p : ℤ) - q : ℤ) := by
    rw [ZMod.coe_valMinAbs]
    dsimp [d]
    push_cast
    abel
  exact (ZMod.natAbs_min_of_le_div_two _ _ _ hd (ZMod.natAbs_valMinAbs_le _)).trans_lt
    (by omega)

private theorem addr_injective {a b W : ℕ} [NeZero (2 * a * W)] [NeZero (2 * b * W)]
    (hW : 0 < W) (o : Site (2 * a * W) (2 * b * W))
    (I : Finset (Site (2 * a * W) (2 * b * W) × ℕ))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 4 * W ≤ siteMaxDist i.1 j.1) :
    Set.InjOn (fun i => tileAddr o i.1) (↑I : Set (Site (2 * a * W) (2 * b * W) × ℕ)) := by
  intro i hi j hj he
  by_contra hne
  have hd := hsep i hi j hj hne
  let c := rectCorner o (W * (tileAddr o j.1).1.val) (W * (tileAddr o j.1).2.val)
  have h₁ : i.1 = rectCorner c (tileOffset W o i.1).1 (tileOffset W o i.1).2 := by
    change tileAddr o i.1 = tileAddr o j.1 at he
    dsimp [c]
    rw [← he]
    exact tile_layout hW o i.1
  have h₂ := tile_layout hW o j.1
  change j.1 = rectCorner c (tileOffset W o j.1).1 (tileOffset W o j.1).2 at h₂
  have hbound₁ := coord_distance c.1 _ _ (Nat.mod_lt (i.1 - o).1.val hW)
    (Nat.mod_lt (j.1 - o).1.val hW)
  have hbound₂ := coord_distance c.2 _ _ (Nat.mod_lt (i.1 - o).2.val hW)
    (Nat.mod_lt (j.1 - o).2.val hW)
  rw [h₁, h₂, siteMaxDist] at hd
  have hbound : siteMaxDist (rectCorner c (tileOffset W o i.1).1 (tileOffset W o i.1).2)
      (rectCorner c (tileOffset W o j.1).1 (tileOffset W o j.1).2) < W := by
    exact max_lt_iff.mpr ⟨hbound₁, hbound₂⟩
  rw [siteMaxDist] at hbound
  omega

private theorem product_integrable {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (I : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ I, Measurable (f i)) (M : ℝ)
    (hb : ∀ i ∈ I, ∀ x, 0 ≤ f i x ∧ f i x ≤ M) :
    Integrable (fun x => ∏ i ∈ I, f i x) μ := by
  apply memLp_one_iff_integrable.mp
  refine MemLp.of_bound (Finset.measurable_prod _ hf).aestronglyMeasurable (M ^ I.card)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i hi => (hb i hi x).1),
    ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i hi => (hb i hi x).1) (fun i hi => (hb i hi x).2)

private theorem sparse_mult {n L J a b W : ℕ} [NeZero a] [NeZero b] [NeZero W]
    [NeZero (2 * W)] {K β p : ℝ} {B : ℕ → ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hK : 0 < K)
    (hs : IsScreenScaleData n L J K β B) (hp : IsPressure n β p)
    (hWidth : W = screenWidth (L ^ J))
    (hex : excess n β p (2 * W) (2 * W) ≤ K)
    (hm : ∀ j ≤ J, ∀ c : Site (2 * W) (2 * W),
      eLpNorm (screenTraceTest L (L ^ J) j β (B j) c) 12
        (torusLaw β (2 * W) (2 * W) n) ≤ ENNReal.ofReal K)
    (I : Finset (Site (2 * a * W) (2 * b * W) × ℕ))
    (hJ : ∀ i ∈ I, i.2 ≤ J)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 4 * W ≤ siteMaxDist i.1 j.1) :
    (∫ q, ∏ i ∈ I, screenTraceTest L (L ^ J) i.2 β (B i.2) i.1 q ^ 2
      ∂torusLaw β (2 * a * W) (2 * b * W) n) ≤
      (Real.exp (K / 4) * (1 + K) ^ 3) ^ I.card := by
  classical
  let t := 2 * a * W
  let w := 2 * b * W
  let μ := torusLaw β t w n
  let : NeZero t := ⟨Nat.mul_ne_zero (by have := NeZero.ne a; omega) (NeZero.ne W)⟩
  let : NeZero w := ⟨Nat.mul_ne_zero (by have := NeZero.ne b; omega) (NeZero.ne W)⟩
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β t w
  have hW0 : 0 < W := NeZero.pos _
  have hbase : 0 < L ^ J := pow_pos (by omega) _
  have hW : 2 ≤ W := by rw [hWidth, screenWidth]; omega
  have ht : W ∣ t := dvd_mul_left _ _
  have hw : W ∣ w := dvd_mul_left _ _
  let G (i : Site t w × ℕ) := goodShifts ht hw i.1 (L ^ i.2)
  let H (k : ZMod W) := I.filter (fun i => k ∈ G i)
  let f (i : Site t w × ℕ) := screenTraceTest (n := n) L (L ^ J) i.2 β (B i.2) i.1
  let P (k : ZMod W) (q : Config (Site t w) n) := ∏ i ∈ H k, (1 + f i q) ^ 3
  let C := Real.exp (K / 4) * (1 + K) ^ 3
  have hC : 1 ≤ C := by
    dsimp [C]
    have h₁ : 1 ≤ Real.exp (K / 4) := Real.one_le_exp (by positivity)
    have h₂ : 1 ≤ (1 + K) ^ 3 := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le h₁ h₂
  have hfreq (i) (hi : i ∈ I) : 2 * W ≤ 3 * (G i).card := by
    have hg := goodShifts_card ht hw i.1 (L ^ i.2)
    have hv : L ^ i.2 ≤ L ^ J := Nat.pow_le_pow_right (by omega) (hJ i hi)
    change W ≤ (G i).card + 2 * (L ^ i.2 + 1) at hg
    have he : W = 16 * L ^ J := hWidth
    omega
  have hb (i) (hi : i ∈ I) : Measurable (f i) ∧ ∀ q, 0 ≤ f i q ∧ f i q ≤ β :=
    traceTest_bounds hn hL hs i.2 (hJ i hi) i.1
  have hP (k : ZMod W) : Integrable (P k) μ := by
    refine product_integrable μ (H k) (fun i q => (1 + f i q) ^ 3) ?_
      ((1 + β) ^ 3) ?_
    · intro i hi
      exact (measurable_const.add (hb i (Finset.mem_filter.mp hi).1).1).pow_const _
    · intro i hi q
      obtain ⟨h₀, h₁⟩ := (hb i (Finset.mem_filter.mp hi).1).2 q
      exact ⟨by positivity, pow_le_pow_left₀ (by positivity) (by linarith) _⟩
  have hInt : Integrable (fun q => ∏ i ∈ I, f i q ^ 2) μ := by
    refine product_integrable μ I (fun i q => f i q ^ 2) ?_ (β ^ 2) ?_
    · exact fun i hi => (hb i hi).1.pow_const _
    · intro i hi q
      exact ⟨sq_nonneg _, pow_le_pow_left₀ ((hb i hi).2 q).1 ((hb i hi).2 q).2 _⟩
  have hshift (k : ZMod W) : (∫ q, P k q ∂μ) ≤ C ^ I.card := by
    let o : Site t w := ((k.val : ZMod t), (k.val : ZMod w))
    have hfit (i : Site t w × ℕ) (hi : i ∈ H k) :=
      goodShifts_fit ht hw i.1 (L ^ i.2) (Finset.mem_filter.mp hi).2
    have hz := addr_injective hW0 o (H k)
      (fun i hi j hj => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    have h := placed_cube_bound hn hL hK hs hp W hW hex hm o (H k)
      (fun i => tileAddr o i.1) (fun i => tileOffset W o i.1) hz
      (fun i hi => ⟨hJ i (Finset.mem_filter.mp hi).1, (hfit i hi).1,
        (hfit i hi).2, tile_layout hW0 o i.1⟩)
    exact h.trans (pow_le_pow_right₀ hC (Finset.card_filter_le _ _))
  have havg (q : Config (Site t w) n) :
      (∏ i ∈ I, f i q ^ 2) ≤ (∑ k, P k q) / (W : ℝ) := by
    calc
      _ ≤ ∏ i ∈ I, (1 + f i q) ^ 2 := Finset.prod_le_prod₀
        (fun _ _ => sq_nonneg _) fun i hi =>
          pow_le_pow_left₀ ((hb i hi).2 q).1 (by linarith) _
      _ ≤ _ := by
        simpa only [P, H, ZMod.card] using
          product_le_shift_average I G (fun i => 1 + f i q)
            (fun i hi => by linarith [(hb i hi).2 q]) (by simpa only [ZMod.card] using hfreq)
  have hsum : Integrable (fun q => (∑ k, P k q) / (W : ℝ)) μ :=
    (integrable_finsetSum _ (fun k _ => hP k)).div_const _
  calc
    _ ≤ ∫ q, (∑ k, P k q) / (W : ℝ) ∂μ := integral_mono hInt hsum havg
    _ = (∑ k, ∫ q, P k q ∂μ) / (W : ℝ) := by
      rw [integral_div, integral_finsetSum _ (fun k _ => hP k)]
    _ ≤ C ^ I.card := by
      apply (div_le_iff₀ (by positivity : 0 < (W : ℝ))).mpr
      calc
        _ ≤ ∑ _ : ZMod W, C ^ I.card := Finset.sum_le_sum fun k _ => hshift k
        _ = _ := by simp [ZMod.card, mul_comm]

private theorem sparse_rect {n L J W : ℕ} [NeZero W] [NeZero (2 * W)]
    {K β p : ℝ} {B : ℕ → ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hK : 0 < K)
    (hs : IsScreenScaleData n L J K β B) (hp : IsPressure n β p)
    (hWidth : W = screenWidth (L ^ J))
    (hex : excess n β p (2 * W) (2 * W) ≤ K)
    (hm : ∀ j ≤ J, ∀ c : Site (2 * W) (2 * W),
      eLpNorm (screenTraceTest L (L ^ J) j β (B j) c) 12
        (torusLaw β (2 * W) (2 * W) n) ≤ ENNReal.ofReal K)
    (t w : ℕ) [NeZero t] [NeZero w] (hdt : 2 * W ∣ t) (hdw : 2 * W ∣ w) :
    ∀ (I : Finset (Site t w × ℕ)),
      (∀ i ∈ I, i.2 ≤ J) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 4 * W ≤ siteMaxDist i.1 j.1) →
      (∫ q, ∏ i ∈ I, screenTraceTest L (L ^ J) i.2 β (B i.2) i.1 q ^ 2
        ∂torusLaw β t w n) ≤ (Real.exp (K / 4) * (1 + K) ^ 3) ^ I.card := by
  obtain ⟨a, ha⟩ := hdt
  obtain ⟨b, hb⟩ := hdw
  have ha0 : a ≠ 0 := by
    intro he
    exact NeZero.ne t (by rw [ha, he, mul_zero])
  have hb0 : b ≠ 0 := by
    intro he
    exact NeZero.ne w (by rw [hb, he, mul_zero])
  let : NeZero a := ⟨ha0⟩
  let : NeZero b := ⟨hb0⟩
  rw [mul_right_comm 2 W a] at ha
  rw [mul_right_comm 2 W b] at hb
  subst t
  subst w
  exact sparse_mult hn hL hK hs hp hWidth hex hm

end SigmaModel.ScreenSparse

namespace SigmaModel

open ScreenSparse

theorem ScreenSparseTraceProduct.proof : ScreenSparseTraceProduct.Stmt := by
  intro n L hn hL _ K hK
  refine ⟨Real.exp (K / 4) * (1 + K) ^ 3, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (one_le_pow₀ (by linarith))
  intro β p B J hs hp
  dsimp only
  intro _ hex hm t w _ _ hdt hdw
  let W := screenWidth (L ^ J)
  have hW0 : 0 < W := by
    have hbase : 0 < L ^ J := pow_pos (by omega) _
    dsimp [W, screenWidth]
    omega
  let : NeZero W := ⟨hW0.ne'⟩
  exact sparse_rect hn hL hK hs hp (W := W) rfl hex hm t w hdt hdw

end SigmaModel
