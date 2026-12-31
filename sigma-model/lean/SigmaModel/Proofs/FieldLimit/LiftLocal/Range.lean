module

public import SigmaModel.Proofs.Cost.LiftOne.ScaleCore
import Mathlib.Analysis.Complex.ExponentialBounds

/-! FieldLiftLocal, L7999–L8002: uniform microscopic range sum. -/

public section

namespace SigmaModel.FieldLiftLocalAux

open CostLiftOne

/-- Sum the microscopic ranges of all lifts, including the parent displacement. -/
theorem collar_range (n L : ℕ) (M : ℝ) (hL : 2 ≤ L) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j k : ℕ} {β : ℝ} {b B : ℕ → ℝ},
      ScaleBounds n L j β M b B → k ≤ j →
      ∑ i ∈ Finset.range k, (L : ℝ)^i * (L + Real.log (b i)^18) ≤
        (L : ℝ)^k * C * Real.log (2 + B k)^18 := by
  obtain ⟨A, hA, hsum⟩ := geometric_lag_sum 18
  let M' := 2 * (1 + increment n L + M)
  let K := M'^18 + (L : ℝ)
  have hinc : 0 ≤ increment n L := le_max_left _ _
  have hM' : 0 ≤ M' := by dsimp [M']; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*A, by positivity, ?_⟩
  intro j k β b B sc hk
  let s := Real.log (2 + B k)
  have hLr : 0 ≤ (L : ℝ) := by positivity
  have hs : 1 ≤ s := by
    have hB := sc.strength k hk
    dsimp [s]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_three])
  have hlog' : 1 + Real.log (B k) ≤ 2 * s := by
    have h : Real.log (B k) ≤ s := Real.log_le_log
      (by linarith [sc.strength k hk] : 0 < B k) (by linarith)
    linarith
  have hcoef : 0 ≤ 1 + increment n L + M := by linarith
  have hpoint (i : ℕ) (hi : i < k) :
      (L : ℝ)^i * (L + Real.log (b i)^18) ≤ K * s^18 *
        ((L : ℝ)^i * (1+(k-i : ℕ))^18) := by
    let t : ℝ := 1 + ((k-i : ℕ) : ℝ)
    have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) (k-i)]
    have hg := sc.log_bound hM hi.le hk
    have hle : Real.log (b i) ≤ M' * s * t := by
      refine hg.trans ?_
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog' hcoef) (show 0 ≤ t by linarith)
      change (1 + increment n L + M) * (1 + Real.log (B k)) * t ≤ M' * s * t
      simpa only [M', mul_left_comm (1 + increment n L + M) 2 s,
        mul_assoc] using h
    have hp := pow_le_pow_left₀ (Real.log_nonneg (sc.nominal i (hi.le.trans hk))) hle 18
    rw [mul_pow, mul_pow] at hp
    have ht' : 1 ≤ s^18 * t^18 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs) (one_le_pow₀ ht)
    have h := add_le_add (le_mul_of_one_le_right hLr ht') hp
    calc
      _ ≤ (L : ℝ)^i * ((L : ℝ) * (s^18 * t^18) + M'^18 * s^18 * t^18) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hLr i)
      _ = (L : ℝ)^i * ((L + M'^18) * (s^18 * t^18)) := by rw [add_mul, mul_assoc (M'^18)]
      _ = K * s^18 * ((L : ℝ)^i * t^18) := by
        rw [show (L : ℝ) + M'^18 = K from add_comm _ _]
        ac_rfl
  calc
    _ ≤ ∑ i ∈ Finset.range k, K * s^18 * ((L : ℝ)^i * (1+(k-i : ℕ))^18) :=
      Finset.sum_le_sum fun i hi => hpoint i (Finset.mem_range.mp hi)
    _ = K * s^18 * ∑ i ∈ Finset.range k, (L : ℝ)^i * (1+(k-i : ℕ))^18 := by
      rw [Finset.mul_sum]
    _ ≤ K * s^18 * (A * (L : ℝ)^k) :=
      mul_le_mul_of_nonneg_left (hsum L k hL) (by positivity)
    _ = (L : ℝ)^k * (K*A) * s^18 := by ac_rfl

end SigmaModel.FieldLiftLocalAux
