module

public import Phi44Eps.Statements.Foundations.FndB.GaussianFields
import Phi44Eps.Proofs.Foundations.SmoothNoise.Grid
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Kolmogorov's criterion with eighth moments

The target is `kolmogorovSupremum` (`paper/phi44eps.tex`, lines 7807–7809). The unit ball lies in a cube of side `2`, which is parametrised by `[0,1]³`. Let `T` be the sum over
`n` of `2⁴ⁿ` times the sum of the eighth powers of the increments between near points of the dyadic grid of mesh `2⁻ⁿ`. Then `𝔼[T] ≤ C A`, because `4 + 3 - 8 < 0`, and
each increment at the scale `2⁻ⁿ` is at most `2^{-n/2} T^{1/8}`. Summation over the scales gives the bound `C |s-t|^{1/2} T^{1/8}` for the increments of the field.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open SmoothNoise

namespace Suprema

/-! ### Hölder continuity from the increments on the grids -/

/-- The ratio `2^{-1/2}`. -/
private noncomputable def ratio : ℝ := √2⁻¹

private theorem ratio_nonneg : 0 ≤ ratio := Real.sqrt_nonneg _

private theorem ratio_sq : ratio ^ 2 = 2⁻¹ := Real.sq_sqrt (by norm_num)

private theorem ratio_le : ratio ≤ 3 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

private theorem ratio_pow_sq (n : ℕ) : (ratio ^ n) ^ 2 = mesh n := by rw [← pow_mul, mul_comm, pow_mul, ratio_sq, mesh]

private theorem nearby_round (n : ℕ) (t : Fin 3 → ℝ) (ht : t ∈ Cube 3) :
    dist (gridPoint (roundGrid (n + 1) t ht)) (gridPoint (refineGrid (roundGrid n t ht))) ≤ 3 * mesh (n + 1) := by
  rw [gridPoint_refineGrid]
  have h₁ := dist_roundGrid_le n t ht
  have h₂ := dist_roundGrid_le (n + 1) t ht
  have h₃ := dist_triangle (gridPoint (roundGrid (n + 1) t ht)) t (gridPoint (roundGrid n t ht))
  rw [dist_comm t] at h₃
  rw [mesh_succ] at h₂ ⊢
  linarith only [h₁, h₂, h₃]

variable {f : (Fin 3 → ℝ) → ℝ} {H : ℝ}

private theorem chain_le (hH : 0 ≤ H) (h : ∀ n, ∀ a : Nearby 3 n, |f (gridPoint a.val.1) - f (gridPoint a.val.2)| ≤ H * ratio ^ n)
    (t : Fin 3 → ℝ) (ht : t ∈ Cube 3) (n m : ℕ) :
    |f (gridPoint (roundGrid (n + m) t ht)) - f (gridPoint (roundGrid n t ht))| ≤ 3 * H * ratio ^ n * (1 - ratio ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := h (n + m + 1) ⟨(roundGrid (n + m + 1) t ht, refineGrid (roundGrid (n + m) t ht)), nearby_of_dist (nearby_round (n + m) t ht)⟩
    dsimp only at h1
    rw [gridPoint_refineGrid] at h1
    have h2 := abs_sub_le (f (gridPoint (roundGrid (n + m + 1) t ht))) (f (gridPoint (roundGrid (n + m) t ht))) (f (gridPoint (roundGrid n t ht)))
    refine (h2.trans (add_le_add h1 ih)).trans ?_
    have h3 : 0 ≤ H * ratio ^ (n + m) := mul_nonneg hH (pow_nonneg ratio_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left ratio_le h3
    have e1 : H * ratio ^ (n + m + 1) = H * ratio ^ (n + m) * ratio := by ring
    have e2 : 3 * H * ratio ^ n * (1 - ratio ^ m) = 3 * H * ratio ^ n - 3 * (H * ratio ^ (n + m)) := by ring
    have e3 : 3 * H * ratio ^ n * (1 - ratio ^ (m + 1)) = 3 * H * ratio ^ n - 3 * (H * ratio ^ (n + m) * ratio) := by ring
    rw [e1, e2, e3]
    linarith only [h4]

private theorem limit_le (hH : 0 ≤ H) (hf : Continuous f)
    (h : ∀ n, ∀ a : Nearby 3 n, |f (gridPoint a.val.1) - f (gridPoint a.val.2)| ≤ H * ratio ^ n) (t : Fin 3 → ℝ) (ht : t ∈ Cube 3) (n : ℕ) :
    |f t - f (gridPoint (roundGrid n t ht))| ≤ 3 * H * ratio ^ n := by
  have hg : Tendsto (fun m => gridPoint (roundGrid (n + m) t ht)) atTop (𝓝 t) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => dist_roundGrid_le (n + m) t ht) ?_)
    have h0 : Tendsto mesh atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact h0.comp (tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id)
  refine le_of_tendsto (((hf.tendsto t).comp hg).sub_const _).abs (Eventually.of_forall fun m => (chain_le hH h t ht n m).trans ?_)
  have h1 : 0 ≤ 3 * H * ratio ^ n := mul_nonneg (by positivity) (pow_nonneg ratio_nonneg _)
  have h2 : 0 ≤ ratio ^ m := pow_nonneg ratio_nonneg _
  exact mul_le_of_le_one_right h1 (by linarith)

/-- The Hölder bound with the exponent `1/2`, squared. -/
private theorem holder_sq (hH : 0 ≤ H) (hf : Continuous f)
    (h : ∀ n, ∀ a : Nearby 3 n, |f (gridPoint a.val.1) - f (gridPoint a.val.2)| ≤ H * ratio ^ n) {s t : Fin 3 → ℝ} (hs : s ∈ Cube 3)
    (ht : t ∈ Cube 3) : (f s - f t) ^ 2 ≤ 98 * H ^ 2 * dist s t := by
  rcases eq_or_ne s t with rfl | hst
  · simp
  have hd : 0 < dist s t := dist_pos.2 hst
  have hd1 : dist s t ≤ 1 := by
    refine (dist_pi_le_iff zero_le_one).2 fun i => ?_
    have h1 : 0 ≤ s i := hs.1 i
    have h2 : s i ≤ 1 := hs.2 i
    have h3 : 0 ≤ t i := ht.1 i
    have h4 : t i ≤ 1 := ht.2 i
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hd hd1 (show (0 : ℝ) < 2⁻¹ by norm_num) (by norm_num)
  change mesh (n + 1) < dist s t at hn1
  change dist s t ≤ mesh n at hn2
  have hab : dist (gridPoint (roundGrid n s hs)) (gridPoint (roundGrid n t ht)) ≤ 3 * mesh n := by
    have h₁ := dist_roundGrid_le n s hs
    have h₂ := dist_roundGrid_le n t ht
    have h₃ := dist_triangle4 (gridPoint (roundGrid n s hs)) s t (gridPoint (roundGrid n t ht))
    rw [dist_comm t] at h₃
    linarith only [h₁, h₂, h₃, hn2]
  have h1 := limit_le hH hf h s hs n
  have h2 := limit_le hH hf h t ht n
  have h3 := h n ⟨(_, _), nearby_of_dist hab⟩
  dsimp only at h3
  have h4 : |f s - f t| ≤ 7 * H * ratio ^ n := by
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  rw [mesh_succ] at hn1
  calc
    (f s - f t) ^ 2 = |f s - f t| ^ 2 := (sq_abs _).symm
    _ ≤ (7 * H * ratio ^ n) ^ 2 := by gcongr
    _ = 49 * H ^ 2 * mesh n := by rw [mul_pow, ratio_pow_sq]; ring
    _ ≤ 49 * H ^ 2 * (2 * dist s t) := by gcongr; linarith
    _ = _ := by ring

/-! ### The sum of all increments -/

variable {Ω : Type}

private noncomputable def level (X : Ω → (Fin 3 → ℝ) → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ a : Nearby 3 n, ENNReal.ofReal ((X ω (gridPoint a.val.1) - X ω (gridPoint a.val.2)) ^ 8)

private noncomputable def total (X : Ω → (Fin 3 → ℝ) → ℝ) (ω : Ω) : ℝ≥0∞ := ∑' n, ENNReal.ofReal (16 ^ n) * level X n ω

private theorem measurable_level [MeasurableSpace Ω] {X : Ω → (Fin 3 → ℝ) → ℝ} (hX : ∀ t, Measurable fun ω => X ω t) (n : ℕ) :
    Measurable (level X n) :=
  Finset.measurable_fun_sum _ fun _ _ => (((hX _).sub (hX _)).pow_const 8).ennreal_ofReal

private theorem measurable_total [MeasurableSpace Ω] {X : Ω → (Fin 3 → ℝ) → ℝ} (hX : ∀ t, Measurable fun ω => X ω t) :
    Measurable (total X) := Measurable.tsum fun n => (measurable_level hX n).const_mul _

private theorem card_le (n : ℕ) : (Fintype.card (Nearby 3 n) : ℝ) ≤ 14 ^ 3 * 8 ^ n := by
  have h : Fintype.card (Nearby 3 n) ≤ (14 * 2 ^ n) ^ 3 := by
    refine (card_nearby_le 3 n).trans (Nat.pow_le_pow_left ?_ 3)
    have := Nat.one_le_two_pow (n := n)
    omega
  have e : (14 * 2 ^ n) ^ 3 = 14 ^ 3 * 8 ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul]
    norm_num
  rw [e] at h
  exact_mod_cast h

private theorem lintegral_total_le [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → (Fin 3 → ℝ) → ℝ} (hX : ∀ t, Measurable fun ω => X ω t) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ s t, ∫⁻ ω, ENNReal.ofReal ((X ω s - X ω t) ^ 8) ∂P ≤ ENNReal.ofReal (M * dist s t ^ 8)) :
    ∫⁻ ω, total X ω ∂P ≤ ENNReal.ofReal (2 * 14 ^ 3 * 3 ^ 8 * M) := by
  have hlevel (n : ℕ) : ENNReal.ofReal (16 ^ n) * ∫⁻ ω, level X n ω ∂P ≤ ENNReal.ofReal (14 ^ 3 * 3 ^ 8 * M * (2⁻¹) ^ n) := by
    unfold level
    rw [lintegral_finsetSum (f := fun (a : Nearby 3 n) ω => ENNReal.ofReal ((X ω (gridPoint a.val.1) - X ω (gridPoint a.val.2)) ^ 8)) _
      fun _ _ => (((hX _).sub (hX _)).pow_const 8).ennreal_ofReal]
    have h1 : ∑ a : Nearby 3 n, ∫⁻ ω, ENNReal.ofReal ((X ω (gridPoint a.val.1) - X ω (gridPoint a.val.2)) ^ 8) ∂P ≤
        ENNReal.ofReal (14 ^ 3 * 8 ^ n * (M * (3 * mesh n) ^ 8)) := by
      refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (M * (3 * mesh n) ^ 8)) fun a _ => ?_).trans ?_
      · refine (h _ _).trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
        exact nearby_dist a
      · rw [nsmul_eq_mul, Finset.card_univ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        have := mesh_pos n
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (card_le n) (by positivity))
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e : (16 : ℝ) ^ n * 8 ^ n * mesh n ^ 8 = (2⁻¹) ^ n := by
      rw [mesh, ← pow_mul, mul_comm n 8, pow_mul, ← mul_pow, ← mul_pow]
      norm_num
    rw [mul_pow, ← e]
    ring
  unfold total
  rw [lintegral_tsum fun n => ((measurable_level hX n).const_mul _).aemeasurable]
  have hg : HasSum (fun n : ℕ => 14 ^ 3 * 3 ^ 8 * M * (2⁻¹ : ℝ) ^ n) (14 ^ 3 * 3 ^ 8 * M * 2) := by
    refine HasSum.mul_left _ ?_
    simpa only [one_div] using hasSum_geometric_two
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (14 ^ 3 * 3 ^ 8 * M * (2⁻¹) ^ n) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [lintegral_const_mul _ (measurable_level hX n)]
      exact hlevel n
    _ = ENNReal.ofReal (14 ^ 3 * 3 ^ 8 * M * 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hg.summable, hg.tsum_eq]
    _ = _ := by congr 1; ring

private theorem increment_le {X : Ω → (Fin 3 → ℝ) → ℝ} {ω : Ω} (hT : total X ω ≠ ⊤) {H : ℝ} (hH : 0 ≤ H) (hH8 : H ^ 8 = (total X ω).toReal)
    (n : ℕ) (a : Nearby 3 n) : |X ω (gridPoint a.val.1) - X ω (gridPoint a.val.2)| ≤ H * ratio ^ n := by
  refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (mul_nonneg hH (pow_nonneg ratio_nonneg _)) ?_
  have h1 : ENNReal.ofReal (16 ^ n) * ENNReal.ofReal ((X ω (gridPoint a.val.1) - X ω (gridPoint a.val.2)) ^ 8) ≤ total X ω := by
    refine le_trans ?_ (ENNReal.le_tsum (f := fun n => ENNReal.ofReal (16 ^ n) * level X n ω) n)
    gcongr
    exact Finset.single_le_sum (f := fun a : Nearby 3 n => ENNReal.ofReal ((X ω (gridPoint a.val.1) - X ω (gridPoint a.val.2)) ^ 8))
      (fun _ _ => zero_le) (Finset.mem_univ a)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hT, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← hH8] at h1
  have e : (ratio ^ n) ^ 8 = (16 ^ n)⁻¹ := by
    rw [show 8 = 2 * 4 from rfl, pow_mul, ratio_pow_sq, mesh, ← pow_mul, mul_comm n 4, pow_mul, ← inv_pow]
    norm_num
  rw [mul_pow, e, (by decide : Even 8).pow_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h1

/-- The eighth powers of all increments in the cube are bounded by one random variable. -/
private theorem holder_total {X : Ω → (Fin 3 → ℝ) → ℝ} {ω : Ω} (hc : Continuous (X ω)) {s t : Fin 3 → ℝ} (hs : s ∈ Cube 3) (ht : t ∈ Cube 3) :
    ENNReal.ofReal ((X ω s - X ω t) ^ 8 / dist s t ^ 4) ≤ ENNReal.ofReal (98 ^ 4) * total X ω := by
  by_cases hT : total X ω = ⊤
  · rw [hT, ENNReal.mul_top (by simp)]
    exact le_top
  set T := (total X ω).toReal with hTdef
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  have hH8 : (T ^ (((8 : ℕ) : ℝ)⁻¹)) ^ 8 = T := Real.rpow_inv_natCast_pow hT0 (by norm_num)
  have hH := Real.rpow_nonneg hT0 (((8 : ℕ) : ℝ)⁻¹)
  have h1 := holder_sq hH hc (increment_le hT hH hH8) hs ht
  rw [← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_mul (by positivity), ← hTdef]
  refine ENNReal.ofReal_le_ofReal (div_le_of_le_mul₀ (by positivity) (by positivity) ?_)
  calc
    _ = ((X ω s - X ω t) ^ 2) ^ 4 := by ring
    _ ≤ (98 * (T ^ (((8 : ℕ) : ℝ)⁻¹)) ^ 2 * dist s t) ^ 4 := by gcongr
    _ = 98 ^ 4 * (T ^ (((8 : ℕ) : ℝ)⁻¹)) ^ 8 * dist s t ^ 4 := by ring
    _ = _ := by rw [hH8]

/-! ### The cube around a ball -/

/-- The parametrisation of the cube of side `2` around `a`. -/
private noncomputable def chart (a : Space) (s : Fin 3 → ℝ) : Space := WithLp.toLp 2 fun i => a i - 1 + 2 * s i

private noncomputable def chartInv (a z : Space) : Fin 3 → ℝ := fun i => (z i - a i + 1) / 2

private theorem chart_chartInv (a z : Space) : chart a (chartInv a z) = z := by
  ext i
  simp only [chart, chartInv]
  ring

private theorem continuous_chart (a : Space) : Continuous (chart a) := by
  unfold chart
  fun_prop

private theorem chartInv_mem {a z : Space} (hz : z ∈ Metric.closedBall a 1) : chartInv a z ∈ Cube 3 := by
  have h (i : Fin 3) : |z i - a i| ≤ 1 := (PiLp.norm_apply_le (z - a) i).trans (by simpa [dist_eq_norm] using hz)
  constructor <;> intro i <;> have := abs_le.1 (h i)
  · change 0 ≤ (z i - a i + 1) / 2
    linarith
  · change (z i - a i + 1) / 2 ≤ 1
    linarith

private theorem norm_chart_sub_le (a : Space) (s t : Fin 3 → ℝ) : ‖chart a s - chart a t‖ ≤ 4 * dist s t := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h (i : Fin 3) : ‖(chart a s - chart a t) i‖ ^ 2 ≤ 4 * dist s t ^ 2 := by
    have h1 : |s i - t i| ≤ dist s t := dist_le_pi_dist s t i
    have e : (chart a s - chart a t) i = 2 * (s i - t i) := by
      simp only [chart, PiLp.sub_apply]
      ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_two, mul_pow]
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg (dist s t)]

private theorem dist_chartInv_le (a z z' : Space) : dist (chartInv a z) (chartInv a z') ≤ ‖z - z'‖ := by
  refine (dist_pi_le_iff (norm_nonneg _)).2 fun i => ?_
  have h : |z i - z' i| ≤ ‖z - z'‖ := PiLp.norm_apply_le (z - z') i
  have e : (z i - a i + 1) / 2 - (z' i - a i + 1) / 2 = (z i - z' i) / 2 := by ring
  rw [Real.dist_eq, chartInv, chartInv, e, abs_div, abs_two]
  linarith [abs_nonneg (z i - z' i)]

private theorem pow_eight_nonneg (x : ℝ) : 0 ≤ x ^ 8 := (by decide : Even 8).pow_nonneg x

/-- One random variable bounds the Hölder quotients of all pairs in the ball. -/
private theorem exists_holder_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (k : Ω → Space → ℝ) (A : ℝ),
    (∀ z, Measurable fun ω => k ω z) → (∀ ω, Continuous (k ω)) → 0 ≤ A →
    (∀ z z', ∫⁻ ω, .ofReal ((k ω z - k ω z') ^ 8) ∂P ≤ .ofReal (A * ‖z - z'‖ ^ 8)) → ∀ a : Space,
      ∃ B : Ω → ℝ≥0∞, Measurable B ∧ ∫⁻ ω, B ω ∂P ≤ .ofReal (C * A) ∧ ∀ ω, ∀ z ∈ Metric.closedBall a 1, ∀ z' ∈ Metric.closedBall a 1,
        ENNReal.ofReal ((k ω z - k ω z') ^ 8 / ‖z - z'‖ ^ 4) ≤ B ω := by
  refine ⟨98 ^ 4 * (2 * 14 ^ 3 * 3 ^ 8 * 4 ^ 8), by positivity, ?_⟩
  intro Ω _ P k A hk hc hA h1 a
  let X : Ω → (Fin 3 → ℝ) → ℝ := fun ω s => k ω (chart a s)
  have hX (t : Fin 3 → ℝ) : Measurable fun ω => X ω t := hk _
  have hXc (ω : Ω) : Continuous (X ω) := (hc ω).comp (continuous_chart a)
  refine ⟨fun ω => ENNReal.ofReal (98 ^ 4) * total X ω, (measurable_total hX).const_mul _, ?_, ?_⟩
  · rw [lintegral_const_mul _ (measurable_total hX)]
    refine (mul_le_mul_right (lintegral_total_le (M := 4 ^ 8 * A) hX (by positivity) fun s t => (h1 _ _).trans
      (ENNReal.ofReal_le_ofReal ?_)) _).trans_eq ?_
    · calc
        _ ≤ A * (4 * dist s t) ^ 8 := by
          gcongr
          exact norm_chart_sub_le a s t
        _ = _ := by ring
    · rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
  · intro ω z hz z' hz'
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (holder_total (hXc ω) (chartInv_mem hz) (chartInv_mem hz'))
    simp only [X, chart_chartInv]
    rcases eq_or_ne z z' with rfl | hne
    · simp
    have hd : 0 < dist (chartInv a z) (chartInv a z') := by
      refine dist_pos.2 fun h => hne ?_
      rw [← chart_chartInv a z, h, chart_chartInv]
    gcongr
    exact dist_chartInv_le a z z'

/-- The value at `z` through the value at the centre and the Hölder quotient. -/
private theorem value_le {k : Space → ℝ} {a z : Space} {b : ℝ≥0∞} (hz : z ∈ Metric.closedBall a 1)
    (h : ENNReal.ofReal ((k z - k a) ^ 8 / ‖z - a‖ ^ 4) ≤ b) :
    ENNReal.ofReal (k z ^ 8) ≤ ENNReal.ofReal (2 ^ 7) * (ENNReal.ofReal (k a ^ 8) + b) := by
  have h2 : ENNReal.ofReal ((k z - k a) ^ 8) ≤ b := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    rcases eq_or_ne z a with rfl | hne
    · simp
    have hn : ‖z - a‖ ≤ 1 := by simpa [dist_eq_norm] using hz
    exact le_div_self (pow_eight_nonneg _) (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 4) (pow_le_one₀ (norm_nonneg _) hn)
  have h3 : k z ^ 8 ≤ 2 ^ 7 * (k a ^ 8 + (k z - k a) ^ 8) := by
    have h4 := add_pow_le (abs_nonneg (k a)) (abs_nonneg (k z - k a)) 8
    have h5 : |k z| ≤ |k a| + |k z - k a| := by simpa using abs_add_le (k a) (k z - k a)
    have h6 := (pow_le_pow_left₀ (abs_nonneg _) h5 8).trans h4
    simpa only [(by decide : Even 8).pow_abs, Nat.add_one_sub_one] using h6
  refine (ENNReal.ofReal_le_ofReal h3).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (pow_eight_nonneg _) (pow_eight_nonneg _)]
  gcongr

end Suprema

open Suprema in
/-- **Kolmogorov's criterion for a continuous field on `ℝ³`.** -/
public theorem kolmogorovSupremum : KolmogorovSupremum.Stmt := by
  obtain ⟨C₁, hC₁, hbound⟩ := exists_holder_bound
  refine ⟨2 ^ 7 * (1 + C₁), ?_⟩
  intro Ω _ P _ k A hk hc h0 h1 a
  -- a negative `A` can be replaced by zero
  wlog hA : 0 ≤ A generalizing A with hwlog
  · have hA' : ENNReal.ofReal A = 0 := ENNReal.ofReal_of_nonpos (by linarith)
    have h := hwlog 0 (fun z => (h0 z).trans (by simp [hA'])) (fun z z' => (h1 z z').trans (by
      rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
      exact zero_le)) le_rfl
    rw [mul_zero, ENNReal.ofReal_zero] at h
    exact ⟨h.1.trans zero_le, h.2.trans zero_le⟩
  obtain ⟨B, hBm, hB, hinc⟩ := hbound Ω P k A hk hc hA h1 a
  have ha : a ∈ Metric.closedBall a 1 := Metric.mem_closedBall_self zero_le_one
  constructor
  · have hm : Measurable fun ω => ENNReal.ofReal (k ω a ^ 8) := ((hk a).pow_const 8).ennreal_ofReal
    have hm' : Measurable fun ω => ENNReal.ofReal (k ω a ^ 8) + B ω := hm.add hBm
    have hp (ω : Ω) : ⨆ z ∈ Metric.closedBall a 1, ENNReal.ofReal (k ω z ^ 8) ≤ ENNReal.ofReal (2 ^ 7) * (ENNReal.ofReal (k ω a ^ 8) + B ω) :=
      iSup₂_le fun z hz => value_le (k := k ω) (a := a) (z := z) hz (hinc ω z hz a ha)
    refine (lintegral_mono hp).trans ?_
    calc
      _ ≤ ENNReal.ofReal (2 ^ 7) * (ENNReal.ofReal A + ENNReal.ofReal (C₁ * A)) := by
        rw [lintegral_const_mul _ hm', lintegral_add_left hm]
        gcongr
        exact h0 a
      _ = _ := by
        rw [← ENNReal.ofReal_add hA (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  · have hle : C₁ * A ≤ 2 ^ 7 * (1 + C₁) * A := by nlinarith only [mul_nonneg hC₁ hA, hA]
    have hp (ω : Ω) : ⨆ z ∈ Metric.closedBall a 1, ⨆ z' ∈ Metric.closedBall a 1, ENNReal.ofReal ((k ω z - k ω z') ^ 8 / ‖z - z'‖ ^ 4) ≤ B ω :=
      iSup₂_le fun z hz => iSup₂_le fun z' hz' => hinc ω z hz z' hz'
    exact (lintegral_mono hp).trans (hB.trans (ENNReal.ofReal_le_ofReal hle))

end Phi44Eps.Proofs
