module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Summing the momentum tail

The increment estimate can be summed at the endpoints of the length bands in
Step 2 of Theorem E (paper lines 5042–5046).
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.MobLim

private theorem geometric_increment_bound (a : ℕ → ℝ) {K q : ℝ} (hq : q < 1)
    (hstep : ∀ n : ℕ, a (n + 1) - a n ≤ K * q ^ n) :
    ∀ n : ℕ, a n ≤ a 0 + K * (1 - q ^ n) / (1 - q) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have he : K * (1 - q ^ (n + 1)) / (1 - q) =
          K * (1 - q ^ n) / (1 - q) + K * q ^ n := by
        rw [pow_succ]
        field_simp [ne_of_gt (sub_pos.mpr hq)]
        ring
      rw [he]
      linarith only [ih, hstep n]

/-- A monotone function of the length is bounded by the geometric sum of its
upper bounds for the increments on the geometric sequence of band endpoints. -/
public theorem band_tail_le {a : ℝ → ℝ} {b K q : ℝ} (hb : 1 < b) (hK : 0 ≤ K)
    (hq₀ : 0 ≤ q) (hq : q < 1) (ha : MonotoneOn a (Set.Ioi 0)) {i : ℕ}
    (hstep : ∀ n : ℕ, a (b ^ (i + n + 1)) - a (b ^ (i + n)) ≤ K * q ^ n)
    {R : ℝ} (hR : 0 < R) : a R ≤ a (b ^ i) + K / (1 - q) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R hb
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hRn : R ≤ b ^ (i + n) :=
    hn.le.trans (pow_le_pow_right₀ hb.le (Nat.le_add_left n i))
  refine (ha hR (pow_pos hb₀ _) hRn).trans ?_
  have h := geometric_increment_bound (fun m => a (b ^ (i + m))) hq
    (fun m => by simpa only [Nat.add_assoc] using hstep m) n
  rw [Nat.add_zero] at h
  refine h.trans (add_le_add_right ?_ _)
  apply (div_le_div_iff_of_pos_right (sub_pos.mpr hq)).2
  exact mul_le_of_le_one_right hK (sub_le_self _ (pow_nonneg hq₀ _))

/-- Uniform smallness of the quadratic and logarithmic errors compared with the
positive first-order term of e.alphazero, used at paper line 5047. -/
public theorem eventually_mul_one_add_abs_log_lt (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), C * (x * (1 + |Real.log x|)) < ε := by
  have hlog : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one)
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := (hid.add hlog.abs).const_mul C
  rw [abs_zero, add_zero, mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε),
    eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with x hx hx₀
  simpa only [abs_mul, abs_of_pos (show 0 < x from hx₀), mul_add, mul_one] using hx

end Phi44.Proofs.MobLim
