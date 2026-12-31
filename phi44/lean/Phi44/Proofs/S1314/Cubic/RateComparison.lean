module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Comparing the two rate identities

The terms at the lower endpoint in line 4878 can be made arbitrarily
small. The energy comparison contributes only a bounded multiple of
its uniform error on the rate interval.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

public theorem cubic_tendsto_lowRate_error :
    Tendsto (fun u : ℝ => u * (1 + Real.log (1 / u)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun u : ℝ => Real.log u * Real.sqrt u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)
  have hc : Tendsto (fun u : ℝ => (Real.sqrt u - Real.log u * Real.sqrt u) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by simpa using (hs.sub hl).pow 2
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hpos : 0 < u := hu
  rw [one_div, Real.log_inv]
  calc
    _ = Real.sqrt u ^ 2 * (1 - Real.log u) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hpos.le]; ring

/-- Subtracting the two identities (e.energy) gives line 4878, with
a separate allowance for each of the two lower-endpoint norm bounds. -/
public theorem cubic_subtract_rate_identities {s₂ s w K U V : ℝ}
    (hs₂ : 0 ≤ s₂) (hs : s₂ ≤ s) (h₁ : s ≤ 1) (hw : 0 ≤ w)
    (N N₀ E E₀ : ℝ → ℝ)
    (hN : s ^ 2 * N s = s₂ ^ 2 * N s₂ + s₂ * E s₂ - s * E s + ∫ u in s₂..s, E u)
    (hN₀ : s ^ 2 * N₀ s = s₂ ^ 2 * N₀ s₂ + s₂ * E₀ s₂ - s * E₀ s + ∫ u in s₂..s, E₀ u)
    (hE : IntervalIntegrable E volume s₂ s) (hE₀ : IntervalIntegrable E₀ volume s₂ s)
    (hK : ∀ u ∈ Icc s₂ s, |E u - w * E₀ u| ≤ K)
    (hU₀ : 0 ≤ N s₂) (hV₀ : 0 ≤ N₀ s₂)
    (hU : s₂ ^ 2 * N s₂ ≤ U) (hV : s₂ ^ 2 * N₀ s₂ ≤ V) :
    s ^ 2 * |N s - w * N₀ s| ≤ U + w * V + 2 * K := by
  have hD₁ : IntervalIntegrable (fun u => w * E₀ u) volume s₂ s := hE₀.const_mul _
  have hsign : 0 ≤ K := (abs_nonneg _).trans (hK _ ⟨le_rfl, hs⟩)
  have hInt : |∫ u in s₂..s, E u - w * E₀ u| ≤ K * (s - s₂) := by
    rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hs)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hs] at hu
    exact hK u (Ioc_subset_Icc_self hu)
  have heq : s ^ 2 * (N s - w * N₀ s) =
      (s₂ ^ 2 * N s₂ - w * (s₂ ^ 2 * N₀ s₂)) + s₂ * (E s₂ - w * E₀ s₂) -
      s * (E s - w * E₀ s) + ∫ u in s₂..s, E u - w * E₀ u := by
    rw [intervalIntegral.integral_sub hE hD₁, intervalIntegral.integral_const_mul,
      mul_sub, hN, show s ^ 2 * (w * N₀ s) = w * (s ^ 2 * N₀ s) by ring, hN₀]
    ring
  have hleft : |s₂ ^ 2 * N s₂ - w * (s₂ ^ 2 * N₀ s₂)| ≤ U + w * V := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hU₀),
      abs_of_nonneg (mul_nonneg hw (mul_nonneg (sq_nonneg _) hV₀))]
    exact add_le_add hU (mul_le_mul_of_nonneg_left hV hw)
  have hstart : |s₂ * (E s₂ - w * E₀ s₂)| ≤ s₂ * K := by
    rw [abs_mul, abs_of_nonneg hs₂]
    exact mul_le_mul_of_nonneg_left (hK s₂ ⟨le_rfl, hs⟩) hs₂
  have hend : |s * (E s - w * E₀ s)| ≤ s * K := by
    rw [abs_mul, abs_of_nonneg (hs₂.trans hs)]
    exact mul_le_mul_of_nonneg_left (hK s ⟨hs, le_rfl⟩) (hs₂.trans hs)
  rw [← abs_of_nonneg (sq_nonneg s), ← abs_mul, heq]
  calc
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans
      (add_le_add_left (abs_add_le _ _) _)) _)
    _ ≤ (U + w * V + s₂ * K + s * K) + K * (s - s₂) :=
      add_le_add (add_le_add (add_le_add hleft hstart) hend) hInt
    _ = U + w * V + 2 * (s * K) := by ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h₁ hsign]

end Phi44.Proofs
