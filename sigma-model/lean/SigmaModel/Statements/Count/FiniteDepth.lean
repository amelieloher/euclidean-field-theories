module

public import SigmaModel.Statements.Count.Rotation
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Finite-depth estimates for p.count.rotation (L7060, L7094–L7103) -/

@[expose] public section

open Filter
open scoped Topology

namespace SigmaModel

/-- At fixed regular parameters every fixed remaining depth is available eventually, L7060. -/
theorem countGridTop_tendsto {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (H : ℝ) :
    Tendsto (gridTop n L H) atTop atTop := by
  have hn' : (0 : ℝ) < (n : ℝ) - 2 := by
    have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL' : (1 : ℝ) < L := by
    have h : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hlog := Real.log_pos hL'
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop
    (max 1 (((m : ℝ) * Real.log L + logLength n H) * ((n : ℝ) - 2)))] with β hβ
  have hβ₁ := (le_max_left _ _).trans hβ
  have hβ₀ : 0 < β := zero_lt_one.trans_le hβ₁
  have hm := (le_max_right _ _).trans hβ
  have hlin : β ≤ 2 * Real.pi * β - Real.log β := by
    have hpi : 0 ≤ Real.pi - 1 := by linarith [Real.pi_gt_three]
    linarith [Real.log_le_sub_one_of_pos hβ₀, mul_nonneg hpi hβ₀.le]
  have hlen : (m : ℝ) * Real.log L + logLength n H ≤ logLength n β :=
    (le_div_iff₀ hn').2 (hm.trans hlin)
  apply Nat.le_floor
  exact (le_div_iff₀ hlog).2 (by linarith)

/-- Iterate the recurrence through a finite number of remaining depths, L7101–L7103. -/
theorem countFiniteDepth : CountFiniteDepth.Stmt := by
  intro C d e hC hbound he hstep
  have htail (m j : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ β in atTop, d j β ≤ C * (1 / 2 : ℝ) ^ m + ε := by
    induction m generalizing j with
    | zero =>
      filter_upwards [hbound j] with β hβ
      simpa using hβ.2.trans (le_add_of_nonneg_right hε.le)
    | succ m ih =>
      have hevent : ∀ᶠ β in atTop, e j β < ε / 2 :=
        (tendsto_order.1 (he j)).2 _ (by positivity)
      filter_upwards [ih (j + 1), hstep j, hevent] with β hi hb hc
      rw [pow_succ]
      linarith
  have hpow : Tendsto (fun m : ℕ => C * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hpow).2 _ hhalf).exists
  filter_upwards [htail m 0 (ε / 2) hhalf, hbound 0] with β hβ hnonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg.1]
  linarith

end SigmaModel
