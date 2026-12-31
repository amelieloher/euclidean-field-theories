module

public import YMFlow.M1.Proofs.Maxwell.Cauchy
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# The cutoff `χ` (Statement 4.18, Step 4)

`chi1` is a smooth even function with `0 ≤ chi1 ≤ 1`, `chi1 = 1` on `[-½,½]`, `chi1 = 0` off `(-1,1)`
(a `ContDiffBump`); `cutF ρ c x = c · chi1(x/ρ)` is the cutoff `χ(k/ρ)` along a line in the direction `e_4`,
`c ∈ [0,1]` the product of the factors of the other three coordinates.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace YMFlow.M1.Maxwell

/-- The bump with radii `½` and `1`. -/
def bump1 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- `χ₁`. -/
def chi1 (t : ℝ) : ℝ := bump1 t

theorem contDiff_chi1 (n : ℕ) : ContDiff ℝ n chi1 := bump1.contDiff

theorem continuous_chi1 : Continuous chi1 := bump1.continuous

theorem chi1_nonneg (t : ℝ) : 0 ≤ chi1 t := bump1.nonneg

theorem chi1_le_one (t : ℝ) : chi1 t ≤ 1 := bump1.le_one

theorem chi1_eq_one {t : ℝ} (ht : |t| ≤ 1 / 2) : chi1 t = 1 :=
  bump1.one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq, sub_zero]; exact ht)

theorem chi1_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : chi1 t = 0 :=
  bump1.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht)

theorem chi1_eventually_one {t : ℝ} (ht : |t| < 1 / 2) : chi1 =ᶠ[𝓝 t] fun _ => 1 := by
  have h : {s : ℝ | |s| < 1 / 2} ∈ 𝓝 t :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  exact eventually_of_mem h fun s hs => chi1_eq_one hs.le

theorem chi1_eventually_zero {t : ℝ} (ht : 1 < |t|) : chi1 =ᶠ[𝓝 t] fun _ => 0 := by
  have h : {s : ℝ | 1 < |s|} ∈ 𝓝 t := (isOpen_lt continuous_const continuous_abs).mem_nhds ht
  exact eventually_of_mem h fun s hs => chi1_eq_zero hs.le

private lemma chi1_deriv_bound (i : ℕ) : ∃ B : ℝ, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ B := by
  have hc : Continuous (iteratedDeriv i chi1) :=
    (contDiff_chi1 i).continuous_iteratedDeriv i le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨B, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-2 : ℝ) 2
  · exact hB t ht
  · have h1 : 1 < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
        linarith
    rw [iteratedDeriv_eq_of_eventuallyEq (chi1_eventually_zero h1) i, iteratedDeriv_const]
    have := hB 0 (by norm_num)
    split_ifs <;> simp only [norm_zero] <;> exact (norm_nonneg _).trans this

/-- A bound `B ≥ 1` of the derivatives of `χ₁` of order at most five. -/
theorem exists_chi1_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ B := by
  choose B hB using chi1_deriv_bound
  refine ⟨1 + ∑ i ∈ Finset.range 6, |B i|, by
    have := Finset.sum_nonneg (s := Finset.range 6) fun i _ => abs_nonneg (B i); linarith,
    fun i hi t => (hB i t).trans ?_⟩
  have h1 : |B i| ≤ ∑ j ∈ Finset.range 6, |B j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_range.2 (by omega))
  linarith [le_abs_self (B i)]

/-- The cutoff along a line: `x ↦ c χ₁(x/ρ)`. -/
def cutF (ρ c : ℝ) (x : ℝ) : ℝ := c * chi1 (x / ρ)

theorem contDiff_cutF (ρ c : ℝ) (n : ℕ) : ContDiff ℝ n (cutF ρ c) := by
  unfold cutF
  exact contDiff_const.mul ((contDiff_chi1 n).comp (contDiff_id.div_const ρ))

theorem iteratedDeriv_cutF (ρ c : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (cutF ρ c) x = c * (ρ⁻¹ ^ n * iteratedDeriv n chi1 (ρ⁻¹ * x)) := by
  have h1 : cutF ρ c = fun x => c * chi1 (ρ⁻¹ * x) := by
    funext x; unfold cutF; rw [div_eq_inv_mul]
  rw [h1, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul (contDiff_chi1 n)]

theorem norm_iteratedDeriv_cutF_le {ρ c B : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ B) {n : ℕ} (hn : n ≤ 5)
    (x : ℝ) : ‖iteratedDeriv n (cutF ρ c) x‖ ≤ B / ρ ^ 5 := by
  rw [iteratedDeriv_cutF, norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hc0,
    norm_inv, Real.norm_eq_abs, abs_of_pos hρ]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num) 0)
  have h1 : ρ⁻¹ ^ n ≤ ρ⁻¹ ^ 5 :=
    pow_le_pow_right₀ (one_le_inv₀ hρ |>.2 hρ1) hn
  calc c * (ρ⁻¹ ^ n * ‖iteratedDeriv n chi1 (ρ⁻¹ * x)‖) ≤ 1 * (ρ⁻¹ ^ 5 * B) := by
        gcongr
        exact hB n hn _
    _ = B / ρ ^ 5 := by rw [inv_pow]; ring

/-- The complementary cutoff `1 - c χ₁(x/ρ)`. -/
theorem norm_iteratedDeriv_one_sub_cutF_le {ρ c B : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ B) {n : ℕ} (hn : n ≤ 5)
    (x : ℝ) : ‖iteratedDeriv n (fun y => 1 - cutF ρ c y) x‖ ≤ 1 + B / ρ ^ 5 := by
  have h := norm_iteratedDeriv_cutF_le hρ hρ1 hc0 hc1 hB hn x
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [iteratedDeriv_zero] at h ⊢
    calc ‖1 - cutF ρ c x‖ ≤ ‖(1 : ℝ)‖ + ‖cutF ρ c x‖ := norm_sub_le _ _
      _ ≤ 1 + B / ρ ^ 5 := by rw [norm_one]; linarith
  · rw [iteratedDeriv_const_sub hn0, iteratedDeriv_neg, norm_neg]
    linarith [show 0 ≤ B / ρ ^ 5 from (norm_nonneg _).trans h]

theorem cutF_eventually_const {ρ c x : ℝ} (hρ : 0 < ρ) (hx : |x| < ρ / 2) :
    cutF ρ c =ᶠ[𝓝 x] fun _ => c := by
  have h : |x / ρ| < 1 / 2 := by
    rw [abs_div, abs_of_pos hρ, div_lt_iff₀ hρ]; linarith
  have hc : Tendsto (fun y : ℝ => y / ρ) (𝓝 x) (𝓝 (x / ρ)) :=
    (continuous_id.div_const ρ).tendsto x
  filter_upwards [hc.eventually (chi1_eventually_one h)] with y hy
  simp only [cutF, hy, mul_one]

theorem cutF_eventually_zero {ρ c x : ℝ} (hρ : 0 < ρ) (hx : ρ < |x|) :
    cutF ρ c =ᶠ[𝓝 x] fun _ => 0 := by
  have h : 1 < |x / ρ| := by
    rw [abs_div, abs_of_pos hρ, lt_div_iff₀ hρ]; linarith
  have hc : Tendsto (fun y : ℝ => y / ρ) (𝓝 x) (𝓝 (x / ρ)) :=
    (continuous_id.div_const ρ).tendsto x
  filter_upwards [hc.eventually (chi1_eventually_zero h)] with y hy
  simp only [cutF, hy, mul_zero]

end YMFlow.M1.Maxwell
