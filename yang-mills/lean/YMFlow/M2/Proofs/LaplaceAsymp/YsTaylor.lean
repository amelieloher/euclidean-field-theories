module

public import YMFlow.M2.Proofs.LaplaceAsymp.Taylor
public import YMFlow.M2.Proofs.LaplaceAsymp.Hess0
public import YMFlow.Paper.Defs.Formal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import YMFlow.Lib.Taylor.Taylor11

/-!
# x.laplaceasymp, helper: the expansion `Y^s = Σ_{j ≤ n} s^j Y_j + O(s^{n+1})`

For a function `f` smooth at `0` and a shift `p`, `s^p f(s v) = Σ_{p ≤ j ≤ n} s^j τ_{j-p}(v) + O(s^{n+1})`
with the Taylor coefficients `τ_k(v)` of `t ↦ f(t v)` (`ray_shift_taylor`). Applied to `Φ(exp A, exp B)`
(`p = 0`, order `n + 2`, the terms of order `0, 1` vanish), to `W_h(exp A)` (`p = 2h - 2`) and to
`log(J(X)/J(0))` (`p = 0`), this gives the expansion of `torusYs` with the coefficients `torusYj`
(`ys_taylor`), with the error `C s^{n+1} (1 + |A| + |B|)^{n+3}` for `s(|A| + |B|) ≤ ρ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open Finset
open scoped Nat

section Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `s^p f(s v) = Σ_{p ≤ j ≤ n} s^j τ_{j-p}(v) + O(s^{n+1}(1+|v|)^{n+1})`. -/
theorem ray_shift_taylor {f : E → ℝ} (hf : ∀ m : ℕ, ContDiffAt ℝ m f 0) (p n : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ v : E, s * ‖v‖ ≤ ρ →
      |s ^ p * f (s • v) - ∑ j ∈ range (n + 1),
          (if p ≤ j then s ^ j * taylorCoeff (j - p) (fun t => f (t • v)) else 0)| ≤
        C * s ^ (n + 1) * (1 + ‖v‖) ^ (n + 1) := by
  by_cases hpn : p ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = p + m := ⟨n - p, by omega⟩
    obtain ⟨ρ, hρ, C₀, hC₀, hT⟩ := exists_taylor_ball m (hf (m + 1))
    refine ⟨ρ, hρ, C₀, hC₀, fun s hs hs1 v hv => ?_⟩
    have hsv : ‖s • v‖ ≤ ρ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]; exact hv
    have h1 := hT (s • v) hsv
    have e1 : ∀ k ∈ range (m + 1), iteratedFDeriv ℝ k f 0 (fun _ => s • v) / k ! =
        s ^ k * taylorCoeff k (fun t => f (t • v)) := by
      intro k _
      rw [← Lib.Taylor.taylorCoeff_ray (hf k), taylorCoeff_ray_smul (hf k)]
    rw [sum_congr rfl e1] at h1
    have e2 : ∑ j ∈ range (p + m + 1),
        (if p ≤ j then s ^ j * taylorCoeff (j - p) (fun t => f (t • v)) else 0) =
        s ^ p * ∑ k ∈ range (m + 1), s ^ k * taylorCoeff k (fun t => f (t • v)) := by
      rw [show p + m + 1 = p + (m + 1) by ring, sum_range_add, mul_sum]
      rw [sum_eq_zero fun j hj => if_neg (by simp at hj; omega), zero_add]
      refine sum_congr rfl fun k _ => ?_
      rw [if_pos (by omega), show p + k - p = k by omega, pow_add]
      ring
    rw [e2, ← mul_sub, abs_mul, abs_of_pos (pow_pos hs p)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow] at h1
    have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
    have h2 : ‖v‖ ^ (m + 1) ≤ (1 + ‖v‖) ^ (p + m + 1) := by
      calc ‖v‖ ^ (m + 1) ≤ (1 + ‖v‖) ^ (m + 1) := pow_le_pow_left₀ hv0 (by linarith) _
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    calc s ^ p * |f (s • v) - ∑ k ∈ range (m + 1), s ^ k * taylorCoeff k (fun t => f (t • v))|
        ≤ s ^ p * (C₀ * (s ^ (m + 1) * ‖v‖ ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C₀ * s ^ (p + m + 1) * ‖v‖ ^ (m + 1) := by ring
      _ ≤ C₀ * s ^ (p + m + 1) * (1 + ‖v‖) ^ (p + m + 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  · push Not at hpn
    obtain ⟨ρ, hρ, C₀, hC₀, hT⟩ := exists_taylor_ball 0 (hf 1)
    refine ⟨ρ, hρ, |f 0| + C₀ * ρ, by positivity, fun s hs hs1 v hv => ?_⟩
    rw [sum_eq_zero fun j hj => if_neg (by simp at hj; omega), sub_zero]
    have hsv : ‖s • v‖ ≤ ρ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]; exact hv
    have h1 := hT (s • v) hsv
    simp only [zero_add, range_one, sum_singleton, iteratedFDeriv_zero_apply, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one] at h1
    have hf1 : |f (s • v)| ≤ |f 0| + C₀ * ρ := by
      have := abs_sub_abs_le_abs_sub (f (s • v)) (f 0)
      nlinarith
    rw [abs_mul, abs_of_pos (pow_pos hs p)]
    have hsp : s ^ p ≤ s ^ (n + 1) := pow_le_pow_of_le_one hs.le hs1 hpn
    have hone : 1 ≤ (1 + ‖v‖) ^ (n + 1) := one_le_pow₀ (by linarith [norm_nonneg v])
    calc s ^ p * |f (s • v)| ≤ s ^ (n + 1) * (|f 0| + C₀ * ρ) :=
          mul_le_mul hsp hf1 (abs_nonneg _) (by positivity)
      _ ≤ s ^ (n + 1) * (|f 0| + C₀ * ρ) * (1 + ‖v‖) ^ (n + 1) := le_mul_of_one_le_right (by positivity) hone
      _ = _ := by ring

omit [FiniteDimensional ℝ E] in
/-- The Taylor coefficients along rays are continuous and of polynomial growth. -/
theorem taylorCoeff_ray_bound {f : E → ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f 0) :
    Continuous (fun v : E => taylorCoeff k (fun t => f (t • v))) ∧
      ∀ v : E, |taylorCoeff k (fun t => f (t • v))| ≤ ‖iteratedFDeriv ℝ k f 0‖ / k ! * ‖v‖ ^ k := by
  have e : (fun v : E => taylorCoeff k (fun t => f (t • v))) =
      fun v => iteratedFDeriv ℝ k f 0 (fun _ => v) / k ! := by
    funext v; exact Lib.Taylor.taylorCoeff_ray hf
  refine ⟨?_, fun v => ?_⟩
  · rw [e]
    exact ((iteratedFDeriv ℝ k f 0).coe_continuous.comp (continuous_pi fun _ => continuous_id)).div_const _
  rw [Lib.Taylor.taylorCoeff_ray hf, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (Lib.Taylor.abs_iteratedFDeriv_diag_le f k 0 v) (by positivity)

end Ray

end YMFlow.M2.Proofs.LaplaceAsymp
