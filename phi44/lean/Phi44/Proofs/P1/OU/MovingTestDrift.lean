module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Cancellation of drift for moving tests

The frozen-test time integral and the frozen-distribution time integral
both approach the same diagonal integral as the mesh tends to zero.
This estimate uses joint continuity on the compact time rectangle.
-/

open Filter MeasureTheory Set Topology

namespace Phi44.Proofs

/-- The two ways of freezing one time variable in the weak equation
differ by at most a prescribed modulus times the interval length. -/
public theorem ou_moving_test_drift_bound {a b : ℝ} (H : ℝ × ℝ → ℝ)
    (hH : ContinuousOn H (Icc a b ×ˢ Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : ℕ → ℝ) (N : ℕ), Monotone t → t 0 = a → t N = b →
      (∀ k < N, t (k + 1) - t k < δ) →
      ‖∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), H (s, t k) - H (t (k + 1), s)‖ ≤
        ε * (b - a) := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH) (ε / 2)
      (by positivity)
  refine ⟨δ, hδ, fun t N ht hzero hlast hmesh => ?_⟩
  have ht_mem {k : ℕ} (hk : k ≤ N) : t k ∈ Icc a b :=
    ⟨hzero ▸ ht (Nat.zero_le k), hlast ▸ ht hk⟩
  calc
    _ ≤ ∑ k ∈ Finset.range N, ‖∫ s in t k..t (k + 1), H (s, t k) - H (t (k + 1), s)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ε * (t (k + 1) - t k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkN := Finset.mem_range.mp hk
      have hle : t k ≤ t (k + 1) := ht (Nat.le_succ k)
      rw [← abs_of_nonneg (sub_nonneg.mpr hle)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le hle] at hs
      have hka := ht_mem hkN.le
      have hkb := ht_mem hkN
      have hsa : s ∈ Icc a b := ⟨hka.1.trans hs.1.le, hs.2.trans hkb.2⟩
      have h₁ := hmod (x := (s, t k)) ⟨hsa, hka⟩ (y := (s, s)) ⟨hsa, hsa⟩ (by
        rw [dist_prod_same_left, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le)]
        linarith [hmesh k hkN, hs.2])
      have h₂ := hmod (x := (s, s)) ⟨hsa, hsa⟩ (y := (t (k + 1), s)) ⟨hkb, hsa⟩ (by
        rw [dist_prod_same_right, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
        linarith [hmesh k hkN, hs.1])
      exact ((dist_triangle (H (s, t k)) (H (s, s)) (H (t (k + 1), s))).trans_lt
        ((add_lt_add h₁ h₂).trans_eq (add_halves ε))).le
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub t, hzero, hlast]

/-- For successive partitions with mesh tending to zero, the two
drift contributions cancel in the limit. -/
public theorem ou_moving_test_drift_limit {a b : ℝ} (H : ℝ × ℝ → ℝ)
    (hH : ContinuousOn H (Icc a b ×ˢ Icc a b))
    (t : ℕ → ℕ → ℝ) (N : ℕ → ℕ) (ht : ∀ n, Monotone (t n))
    (hzero : ∀ n, t n 0 = a) (hlast : ∀ n, t n (N n) = b)
    (hmesh : ∀ δ > 0, ∀ᶠ n in atTop, ∀ k < N n, t n (k + 1) - t n k < δ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (N n),
      ∫ s in t n k..t n (k + 1), H (s, t n k) - H (t n (k + 1), s)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hab : a ≤ b := by rw [← hzero 0, ← hlast 0]; exact ht 0 (Nat.zero_le _)
  let d := b - a
  have hd : 0 ≤ d := sub_nonneg.mpr hab
  obtain ⟨δ, hδ, hbound⟩ := ou_moving_test_drift_bound H hH
    (show 0 < ε / (d + 1) by positivity)
  filter_upwards [hmesh δ hδ] with n hn
  rw [dist_zero_right]
  exact (hbound (t n) (N n) (ht n) (hzero n) (hlast n) hn).trans_lt (by
    change ε / (d + 1) * d < ε
    simpa [div_mul_eq_mul_div] using
      (div_lt_iff₀ (show 0 < d + 1 by positivity)).mpr (by nlinarith : ε * d < ε * (d + 1)))

end Phi44.Proofs
