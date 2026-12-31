module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Limits of quotients of logarithms

Paper `paper/phi44eps.tex`, lines 5426–5442, the proof of Theorem E: from bounds by powers with exponents that are off by an arbitrary `η > 0`, to the limits of the quotients of logarithms.

* `tendsto_div_of_slack`: if `|Y - κX| ≤ ηX + d_η` for all small `η > 0` and `X → ∞`, then `Y/X → κ`.
* `log_of_power_bounds`: two bounds by powers of `R` as a bound of the logarithm.
* `tendsto_rescale`: a factor in the variable does not change the limit ("the factor `1+g` in `λ_t` does not change the limits").
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.Exponents

/-- If `|Y - κX| ≤ ηX + d_η` eventually, for every small `η > 0`, and `X → ∞`, then `Y/X → κ`. -/
theorem tendsto_div_of_slack {ι : Type*} {l : Filter ι} {X Y : ι → ℝ} {κ η₀ : ℝ} (hη₀ : 0 < η₀) (hX : Tendsto X l atTop)
    (h : ∀ η : ℝ, 0 < η → η < η₀ → ∃ d : ℝ, ∀ᶠ i in l, |Y i - κ * X i| ≤ η * X i + d) : Tendsto (fun i => Y i / X i) l (𝓝 κ) := by
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨d, hd⟩ := h (min (η₀ / 2) (e / 2)) (by positivity) ((min_le_left _ _).trans_lt (by linarith))
  filter_upwards [hd, hX.eventually_gt_atTop (max 1 (2 * d / e))] with i h1 h2
  have h3 : 0 < X i := one_pos.trans ((le_max_left _ _).trans_lt h2)
  have h4 : 2 * d < X i * e := (div_lt_iff₀ he).1 ((le_max_right _ _).trans_lt h2)
  have h5 : min (η₀ / 2) (e / 2) * X i ≤ e / 2 * X i := mul_le_mul_of_nonneg_right (min_le_right _ _) h3.le
  have e1 : Y i / X i - κ = (Y i - κ * X i) / X i := by field_simp
  rw [Real.dist_eq, e1, abs_div, abs_of_pos h3, div_lt_iff₀ h3]
  linarith

/-- Two bounds by powers of `R`, as a bound of the logarithm. -/
theorem log_of_power_bounds {c C R y κ η : ℝ} (hc : 0 < c) (hR : 0 < R) (h1 : c * R ^ (κ - η) ≤ y) (h2 : y ≤ C * R ^ (κ + η)) :
    |Real.log y - κ * Real.log R| ≤ η * Real.log R + (|Real.log c| + |Real.log C|) := by
  have hp1 := Real.rpow_pos_of_pos hR (κ - η)
  have hp2 := Real.rpow_pos_of_pos hR (κ + η)
  have hy : 0 < y := (mul_pos hc hp1).trans_le h1
  have hC : 0 < C := pos_of_mul_pos_left (hy.trans_le h2) hp2.le
  have h3 := Real.log_le_log (mul_pos hc hp1) h1
  have h4 := Real.log_le_log hy h2
  rw [Real.log_mul hc.ne' hp1.ne', Real.log_rpow hR] at h3
  rw [Real.log_mul hC.ne' hp2.ne', Real.log_rpow hR] at h4
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
  · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]

/-- `log(1/t) → ∞` as `t ↓ 0`. -/
theorem tendsto_log_one_div : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
  simpa only [one_div, Real.log_inv, Function.comp_def] using tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- `t/m ↓ 0` as `t ↓ 0`. -/
theorem tendsto_div_nhdsGT {m : ℝ} (hm : 0 < m) : Tendsto (fun t : ℝ => t / m) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => t / m) (𝓝 0) (𝓝 (0 / m)) := tendsto_id.div_const m
    rw [zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_pos ht hm

/-- A factor in the variable does not change the limit of the quotient with `log(1/t)`. -/
theorem tendsto_rescale {m κ : ℝ} (hm : 0 < m) {Y : ℝ → ℝ} (h : Tendsto (fun t : ℝ => Y t / Real.log (1 / t)) (𝓝[>] 0) (𝓝 κ)) :
    Tendsto (fun t : ℝ => Y (t / m) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 κ) := by
  have h1 := h.comp (tendsto_div_nhdsGT hm)
  have h2 : Tendsto (fun t : ℝ => Real.log (1 / (t / m)) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_div_of_slack one_pos tendsto_log_one_div fun η hη _ => ⟨|Real.log m|, ?_⟩
    filter_upwards [self_mem_nhdsWithin, tendsto_log_one_div.eventually_ge_atTop 0] with t ht hL
    have ht' : (0 : ℝ) < t := ht
    have e : Real.log (1 / (t / m)) - 1 * Real.log (1 / t) = Real.log m := by
      rw [one_div_div, Real.log_div hm.ne' ht'.ne', one_div, Real.log_inv]; ring
    rw [e]
    have := mul_nonneg hη.le hL
    linarith
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [((tendsto_log_one_div.comp (tendsto_div_nhdsGT hm)).eventually_gt_atTop 0)] with t ht
  have ht' : Real.log (1 / (t / m)) ≠ 0 := ne_of_gt ht
  exact div_mul_div_cancel₀ ht'

end Phi44Eps.Proofs.Exponents
