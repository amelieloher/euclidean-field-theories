module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum

/-!
# Time and scale estimates for the links

The time choice in Step 2 and the geometric sum in Step 3 of Theorem C,
paper lines 3322 and 3338–3346.
-/

open Filter Real
open scoped ENNReal

namespace Phi44.Proofs

/-- A finite initial discrepancy can be damped below any positive target by
choosing the link time after the coupling and the torus. -/
public theorem coupling_transient_time {D : ℝ≥0∞} (hD : D < ⊤)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ENNReal.ofReal (exp (-τ / s)) * D ≤ ENNReal.ofReal ε := by
  let z := 1 + D.toReal / ε
  have hz : 0 < z := by dsimp [z]; positivity
  have hz₁ : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  refine ⟨s * log z, mul_nonneg hs.le (log_nonneg hz₁), ?_⟩
  have he : exp (-(s * log z) / s) = z⁻¹ := by
    rw [show -(s * log z) / s = -log z by field_simp, Real.exp_neg, Real.exp_log hz]
  rw [he, ← ENNReal.ofReal_toReal hD.ne, ← ENNReal.ofReal_mul (inv_nonneg.mpr hz.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hz]
  dsimp only [z]
  rw [mul_add, mul_one, mul_comm ε, div_mul_cancel₀ _ hε.ne']
  exact le_add_of_nonneg_left hε.le

private theorem one_add_nat_le_two_pow (n : ℕ) : (1 : ℝ) + n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, Nat.cast_nonneg (α := ℝ) n]

private theorem weighted_geom_sum_le {b : ℝ} (hb : 3 ≤ b) (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 + (k : ℝ)) / b ^ k) ≤ 3 := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  calc
    _ ≤ ∑ k ∈ Finset.range n, (2 / 3 : ℝ) ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      calc
        _ ≤ (2 : ℝ) ^ k / b ^ k := div_le_div_of_nonneg_right (one_add_nat_le_two_pow k) (by positivity)
        _ ≤ (2 / 3 : ℝ) ^ k := by
          rw [← div_pow]
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hb) _
    _ ≤ 3 := by
      have h := geom_sum_mul_neg (2 / 3 : ℝ) n
      linarith only [h, pow_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) n]

/-- Both sides of the distinguished scale contribute at most a constant
times its length. This is the sum on paper line 3342. -/
public theorem coupling_link_scale_sum {b : ℝ} (hb : 3 ≤ b) (m M : ℕ) :
    (m : ℝ) + 2 + (∑ i ∈ Finset.range (m + 1), (1 + (m - i : ℕ)) * b ^ i) +
      (∑ i ∈ Finset.Ico (m + 1) (M + 1), (1 + (i - m : ℕ)) * (b ^ m) ^ 2 / b ^ i) ≤
      8 * b ^ m := by
  have hb₀ : 0 < b := by linarith
  have hb₂ : 2 ≤ b := by linarith
  have hm : (m : ℝ) + 2 ≤ 2 * b ^ m := by
    have h := (one_add_nat_le_two_pow m).trans (pow_le_pow_left₀ (by norm_num) hb₂ m)
    have hm₁ : (1 : ℝ) ≤ b ^ m := one_le_pow₀ (by linarith)
    linarith only [h, hm₁]
  have hleft :
      (∑ i ∈ Finset.range (m + 1), (1 + (m - i : ℕ)) * b ^ i) ≤ 3 * b ^ m := by
    have hr := Finset.sum_range_reflect (fun i => (1 + (m - i : ℕ)) * b ^ i) (m + 1)
    rw [← hr]
    calc
      _ = (∑ i ∈ Finset.range (m + 1), (1 + (i : ℝ)) / b ^ i) * b ^ m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.add_sub_cancel, Nat.sub_sub_self hle]
        have hpow : b ^ m = b ^ (m - i) * b ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hpow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (weighted_geom_sum_le hb _) (by positivity)
  have hright :
      (∑ i ∈ Finset.Ico (m + 1) (M + 1), (1 + (i - m : ℕ)) * (b ^ m) ^ 2 / b ^ i) ≤ 3 * b ^ m := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc
      _ = (∑ k ∈ Finset.range (M + 1 - (m + 1)), (1 + ((k + 1 : ℕ) : ℝ)) / b ^ (k + 1)) * b ^ m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hi : m + 1 + k = m + (k + 1) := by omega
        rw [show m + 1 + k - m = k + 1 by omega, hi, pow_add]
        field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h := weighted_geom_sum_le hb ((M + 1 - (m + 1)) + 1)
        rw [Finset.sum_range_succ'] at h
        have h0 : (0 : ℝ) ≤ (1 + ((0 : ℕ) : ℝ)) / b ^ (0 : ℕ) := by positivity
        exact (le_add_of_nonneg_right h0).trans h
  linarith only [hm, hleft, hright]

end Phi44.Proofs
