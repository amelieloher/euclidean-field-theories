module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Lib.Series.PK1

/-!
# YMFlow.Lib.Taylor.PK1

Library subject `Taylor`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Compositions.Smooth`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped ContDiff
open YMFlow

/-- Smooth compactly supported functions have bounded derivatives. -/
theorem deriv_bound_of_compact {f : (Dir → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (m : ℕ) :
    ∃ B : ℝ, ∀ w, ‖iteratedFDeriv ℝ m f w‖ ≤ B := by
  have hc : Continuous (fun w => ‖iteratedFDeriv ℝ m f w‖) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨B, hB⟩ := hc.bddAbove_range_of_hasCompactSupport (hs.iteratedFDeriv m).norm
  exact ⟨B, fun w => hB ⟨w, rfl⟩⟩

/-- The bump at `w₀` which is one on the ball of radius `¼` and vanishes outside the ball of radius `½`. -/
def bumpAt (w₀ : Dir → ℝ) : ContDiffBump w₀ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem iteratedFDeriv_bump_zero {w₀ w : Dir → ℝ} (h : 1 / 2 < ‖w - w₀‖) (m : ℕ) :
    iteratedFDeriv ℝ m (bumpAt w₀) w = 0 := by
  have hw : w ∉ tsupport (bumpAt w₀) := by
    rw [ContDiffBump.tsupport_eq, Metric.mem_closedBall, dist_eq_norm, not_le]
    exact h
  by_contra hne
  exact hw (support_iteratedFDeriv_subset m (Function.mem_support.mpr hne))

/-- **Series of smooth functions with locally summable bounds.** -/
theorem tsum_contDiff {ι : Type} {f : ι → (Dir → ℝ) → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ (q : ℕ) (w₀ : Dir → ℝ), ∃ v : ι → ℝ, Summable v ∧
      ∀ i w, ‖w - w₀‖ < 1 → ‖iteratedFDeriv ℝ q (f i) w‖ ≤ v i) :
    ContDiff ℝ ∞ (fun w => ∑' i, f i w) ∧
      ∀ q w, iteratedFDeriv ℝ q (fun w => ∑' i, f i w) w = ∑' i, iteratedFDeriv ℝ q (f i) w := by
  have key : ∀ w₀ : Dir → ℝ, ContDiffAt ℝ ∞ (fun w => ∑' i, f i w) w₀ ∧
      ∀ q, iteratedFDeriv ℝ q (fun w => ∑' i, f i w) w₀ = ∑' i, iteratedFDeriv ℝ q (f i) w₀ := by
    intro w₀
    set ψ := bumpAt w₀
    have hψ : ContDiff ℝ ∞ (fun w => ψ w) := ψ.contDiff
    choose v hvs hv using hb
    choose Bψ hBψ using fun m => deriv_bound_of_compact hψ ψ.hasCompactSupport m
    set g : ι → (Dir → ℝ) → ℝ := fun i w => ψ w * f i w
    have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i => hψ.mul (hf i)
    set V : ℕ → ι → ℝ := fun k i => ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * Bψ m * v (k - m) w₀ i
    have hV : ∀ k : ℕ, Summable (V k) := fun k =>
      summable_sum fun m _ => (hvs (k - m) w₀).mul_left _
    have hgV : ∀ (k : ℕ) (i : ι) (w : Dir → ℝ), ‖iteratedFDeriv ℝ k (g i) w‖ ≤ V k i := by
      intro k i w
      refine (norm_iteratedFDeriv_mul_le hψ (hf i) w (by exact_mod_cast le_top)).trans ?_
      refine Finset.sum_le_sum fun m _ => ?_
      by_cases hw : ‖w - w₀‖ < 1
      · refine mul_le_mul (mul_le_mul_of_nonneg_left (hBψ m w) (by positivity)) (hv _ _ i w hw)
          (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans (hBψ m w)))
      · rw [iteratedFDeriv_bump_zero (by linarith) m, norm_zero, mul_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (by positivity) ((norm_nonneg _).trans (hBψ m w)))
          ((norm_nonneg _).trans (hv _ _ i w₀ (by simp)))
    have hG : ContDiff ℝ ∞ (fun w => ∑' i, g i w) :=
      contDiff_tsum hg (fun k _ => hV k) fun k i w _ => hgV k i w
    have hloc : ∀ i, g i =ᶠ[nhds w₀] f i := by
      intro i
      filter_upwards [Metric.ball_mem_nhds w₀ (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
      simp only [g]
      rw [ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw), one_mul]
    have heq : (fun w => ∑' i, g i w) =ᶠ[nhds w₀] fun w => ∑' i, f i w := by
      filter_upwards [Metric.ball_mem_nhds w₀ (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
      refine tsum_congr fun i => ?_
      simp only [g]
      rw [ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw), one_mul]
    refine ⟨hG.contDiffAt.congr_of_eventuallyEq heq.symm, fun q => ?_⟩
    rw [← (heq.iteratedFDeriv ℝ q).eq_of_nhds,
      iteratedFDeriv_tsum_apply hg (fun k _ => hV k) (fun k i w _ => hgV k i w) (by exact_mod_cast le_top)]
    exact tsum_congr fun i => ((hloc i).iteratedFDeriv ℝ q).eq_of_nhds
  exact ⟨contDiff_iff_contDiffAt.mpr fun w => (key w).1, fun q w => (key w).2 q⟩

/-- **Leibniz with weights.** -/
theorem leibniz_weight {P g : (Dir → ℝ) → ℝ} (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g) {m e : ℝ}
    {A B : ℕ → ℝ} {L : ℝ} (w : Dir → ℝ)
    (hPb : ∀ i, ‖iteratedFDeriv ℝ i P w‖ ≤ A i * YMFlow.Lib.Series.Wt w ^ (m - i))
    (hgb : ∀ i, ‖iteratedFDeriv ℝ i g w‖ ≤ B i * YMFlow.Lib.Series.Wt w ^ (e - i) * L) (q : ℕ) :
    ‖iteratedFDeriv ℝ q (fun v => P v * g v) w‖ ≤
      (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * A i * B (q - i)) * YMFlow.Lib.Series.Wt w ^ (m + e - q) * L := by
  refine (norm_iteratedFDeriv_mul_le hP hg w (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hA : 0 ≤ A i := by
    have := (norm_nonneg _).trans (hPb i)
    exact nonneg_of_mul_nonneg_left this (YMFlow.Lib.Series.Wt_rpow_pos _ w)
  have e1 : YMFlow.Lib.Series.Wt w ^ (m - i) * YMFlow.Lib.Series.Wt w ^ (e - ↑(q - i)) = YMFlow.Lib.Series.Wt w ^ (m + e - q) := by
    rw [← Real.rpow_add (YMFlow.Lib.Series.Wt_pos w)]
    congr 1
    push_cast [hiq]
    ring
  calc (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i P w‖ * ‖iteratedFDeriv ℝ (q - i) g w‖
      ≤ (q.choose i : ℝ) * (A i * YMFlow.Lib.Series.Wt w ^ (m - i)) * (B (q - i) * YMFlow.Lib.Series.Wt w ^ (e - ↑(q - i)) * L) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hPb i) (by positivity)) (hgb _) (norm_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg hA (YMFlow.Lib.Series.Wt_rpow_pos _ w).le))
    _ = (q.choose i : ℝ) * A i * B (q - i) * (YMFlow.Lib.Series.Wt w ^ (m - i) * YMFlow.Lib.Series.Wt w ^ (e - ↑(q - i))) * L := by ring
    _ = _ := by rw [e1]

theorem hasDerivAt_line {g : (Dir → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (q : ℕ) (w u : Dir → ℝ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => iteratedFDeriv ℝ q g (w - θ • u))
      (fderiv ℝ (iteratedFDeriv ℝ q g) (w - θ • u) (-u)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => w - θ • u) (-u) θ := by
    simpa using ((hasDerivAt_id θ).smul_const u).const_sub w
  have h2 : DifferentiableAt ℝ (iteratedFDeriv ℝ q g) (w - θ • u) :=
    (hg.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)).differentiableAt
  exact h2.hasFDerivAt.comp_hasDerivAt θ h1

/-- **First order.** -/
theorem taylor1 {g : (Dir → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (q : ℕ) (w u : Dir → ℝ) {B : ℝ}
    (hB : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (q + 1) g (w - θ • u)‖ ≤ B) :
    ‖iteratedFDeriv ℝ q g (w - u) - iteratedFDeriv ℝ q g w‖ ≤ B * ‖u‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun θ : ℝ => iteratedFDeriv ℝ q g (w - θ • u))
    (C := B * ‖u‖) (fun θ _ => (hasDerivAt_line hg q w u θ).hasDerivWithinAt) (fun θ hθ => ?_) 1
    (Set.right_mem_Icc.mpr zero_le_one)
  · simpa using h
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_fderiv_iteratedFDeriv, norm_neg]
    exact mul_le_mul_of_nonneg_right (hB θ (Set.Ico_subset_Icc_self hθ)) (norm_nonneg u)

theorem norm_fderiv_iteratedFDeriv_sub {g : (Dir → ℝ) → ℝ} (q : ℕ) (a a' : Dir → ℝ) :
    ‖fderiv ℝ (iteratedFDeriv ℝ q g) a - fderiv ℝ (iteratedFDeriv ℝ q g) a'‖ =
      ‖iteratedFDeriv ℝ (q + 1) g a - iteratedFDeriv ℝ (q + 1) g a'‖ := by
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_apply,
    ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]

/-- **Second order.** -/
theorem taylor2 {g : (Dir → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (q : ℕ) (w u : Dir → ℝ) {B : ℝ}
    (hB : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (q + 2) g (w - θ • u)‖ ≤ B) :
    ‖iteratedFDeriv ℝ q g (w - u) - iteratedFDeriv ℝ q g w + fderiv ℝ (iteratedFDeriv ℝ q g) w u‖ ≤
      B * ‖u‖ ^ 2 := by
  set D := fderiv ℝ (iteratedFDeriv ℝ q g)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun θ _ => ((hasDerivAt_line hg q w u θ).add ((hasDerivAt_id θ).smul_const (D w u))).hasDerivWithinAt)
    (C := B * ‖u‖ ^ 2) (fun θ hθ => ?_) 1 (Set.right_mem_Icc.mpr zero_le_one)
  · have h' : ‖(iteratedFDeriv ℝ q g (w - u) + D w u) - iteratedFDeriv ℝ q g w‖ ≤ B * ‖u‖ ^ 2 := by
      simpa using h
    calc ‖iteratedFDeriv ℝ q g (w - u) - iteratedFDeriv ℝ q g w + D w u‖
        = ‖(iteratedFDeriv ℝ q g (w - u) + D w u) - iteratedFDeriv ℝ q g w‖ := by congr 1; abel
      _ ≤ B * ‖u‖ ^ 2 := h'
  · have hθ' := Set.Ico_subset_Icc_self hθ
    have e : D (w - θ • u) (-u) + (1 : ℝ) • D w u = (D w - D (w - θ • u)) u := by
      rw [map_neg, one_smul, show (D w - D (w - θ • u)) u = D w u - D (w - θ • u) u from rfl]
      abel
    show ‖D (w - θ • u) (-u) + (1 : ℝ) • D w u‖ ≤ B * ‖u‖ ^ 2
    rw [e]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_fderiv_iteratedFDeriv_sub, norm_sub_rev]
    have h1 := taylor1 (g := g) hg (q + 1) w (θ • u) (B := B) fun θ' hθ'' => by
      have := hB (θ' * θ) ⟨mul_nonneg hθ''.1 hθ'.1, mul_le_one₀ hθ''.2 hθ'.1 hθ'.2⟩
      rwa [mul_smul] at this
    have hu : ‖θ • u‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ'.1]
      exact mul_le_of_le_one_left (norm_nonneg u) hθ'.2
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Set.left_mem_Icc.mpr zero_le_one))
    calc ‖iteratedFDeriv ℝ (q + 1) g (w - θ • u) - iteratedFDeriv ℝ (q + 1) g w‖ * ‖u‖ ≤ B * ‖θ • u‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg u)
      _ ≤ B * ‖u‖ * ‖u‖ := by gcongr
      _ = B * ‖u‖ ^ 2 := by ring

end YMFlow.Lib.Taylor
