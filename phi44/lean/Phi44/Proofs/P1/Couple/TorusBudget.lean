module

public import Phi44.Proofs.P1.Couple.LinkBudget

/-! Summation of the two carry regimes in the torus bound, paper lines 3338–3346. -/

open Real

namespace Phi44.Proofs

private theorem scale_weight {t : ℝ} (ht : 1 ≤ t) (m i : ℕ) :
    (t + i)⁻¹ ≤ (1 + ((m - i : ℕ) : ℝ)) * (t + m)⁻¹ := by
  have ht₀ : 0 < t := by linarith
  rw [← one_div, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  by_cases hi : i ≤ m
  · have hcast : ((m - i : ℕ) : ℝ) = (m : ℝ) - i := Nat.cast_sub hi
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (m - i))
      (show 0 ≤ t + i - 1 by linarith [Nat.cast_nonneg (α := ℝ) i])
    rw [hcast] at h ⊢
    nlinarith only [h]
  · have hmi : (m : ℝ) ≤ i := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hi))
    simp only [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hi)), Nat.cast_zero,
      add_zero, one_mul]
    linarith only [hmi]

private theorem torus_log_bound {b t R ρ : ℝ} (hb : 3 ≤ b) (ht : 1 ≤ t)
    (hR : 0 < R) (hρ : 0 < ρ) (m : ℕ) (hρ' : ρ ≤ R * b ^ m) :
    t + log (2 + ρ) ≤ (1 + log (2 + R) + log b) * (t + m) := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  have hlog := log_le_log (show 0 < 2 + ρ by positivity)
    (show 2 + ρ ≤ (2 + R) * b ^ m by
      have h := one_le_pow₀ (n := m) hb₁
      nlinarith only [hρ', h])
  rw [log_mul (by positivity) (by positivity), log_pow] at hlog
  have hlogR : 0 ≤ log (2 + R) := log_nonneg (by linarith)
  have hlogb : 0 ≤ log b := log_nonneg hb₁
  have hA := mul_nonneg hlogR (show 0 ≤ t + m - 1 by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hB := mul_nonneg hlogb (show 0 ≤ t by linarith)
  nlinarith only [hlog, hA, hB, Nat.cast_nonneg (α := ℝ) m]

/-- At fixed block side, the two carry estimates yield a constant uniform
in the coupling, the torus depth, and the distinguished scale. -/
public theorem coupling_torus_link_budget {b t K A R ρ : ℝ}
    (hb : 3 ≤ b) (ht : 1 ≤ t) (hK : 0 < K) (hA : 0 < A) (hR : 0 < R) (hρ : 0 < ρ)
    (m M : ℕ) (hm : m ≤ M) (hρlo : b ^ m ≤ R * ρ) (hρhi : ρ ≤ R * b ^ m)
    (γ a : ℕ → ℝ) (hγ : ∀ i ≤ M, 0 ≤ γ i ∧ γ i ≤ K / (t + i))
    (ha : ∀ i ≤ M, 0 ≤ a i)
    (hlo : ∀ i ≤ m, a i ≤ A * b ^ i)
    (hhi : ∀ i, m < i → i ≤ M → a i ≤ A * ((b ^ m) ^ 2 / b ^ i))
    {err : ℝ} (herr : err ≤ A * K / t + ∑ i ∈ Finset.range (M + 1), γ i * a i) :
    err ≤ (8 * A * K * R * (1 + log (2 + R) + log b)) * ρ / (t + log (2 + ρ)) := by
  have ht₀ : 0 < t := by linarith
  have hb₀ : 0 < b := by linarith
  have hm₀ : 0 < t + (m : ℝ) := by positivity
  let c := A * K / (t + m)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hbare : A * K / t ≤ c * ((m : ℝ) + 2) := by
    have h := mul_le_mul_of_nonneg_left (scale_weight ht m 0)
      (show 0 ≤ A * K by positivity)
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero] at h
    calc
      _ ≤ c * (1 + (m : ℝ)) := by simpa only [c, div_eq_mul_inv, mul_assoc,
        mul_left_comm, mul_comm] using h
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc
  let L := ∑ i ∈ Finset.range (m + 1), (1 + ((m - i : ℕ) : ℝ)) * b ^ i
  let U := ∑ i ∈ Finset.Ico (m + 1) (M + 1), (1 + ((i - m : ℕ) : ℝ)) * (b ^ m) ^ 2 / b ^ i
  have hleft : (∑ i ∈ Finset.range (m + 1), γ i * a i) ≤ c * L := by
    dsimp only [L]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hγ' := (hγ i (hi'.trans hm)).2
    have h := mul_le_mul (hγ'.trans (mul_le_mul_of_nonneg_left (scale_weight ht m i) hK.le))
      (hlo i hi') (ha i (hi'.trans hm)) (by positivity)
    simpa only [c, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hright : (∑ i ∈ Finset.Ico (m + 1) (M + 1), γ i * a i) ≤ c * U := by
    dsimp only [U]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hmi : m < i := (Finset.mem_Ico.mp hi).1
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    have hd : (t + (i : ℝ))⁻¹ ≤ (t + (m : ℝ))⁻¹ :=
      inv_anti₀ hm₀ (add_le_add_right (Nat.cast_le.mpr hmi.le : (m : ℝ) ≤ i) t)
    have h := mul_le_mul ((hγ i hiM).2.trans (mul_le_mul_of_nonneg_left hd hK.le))
      (hhi i hmi hiM) (ha i hiM) (by positivity)
    have hx : 0 ≤ (c * ((b ^ m) ^ 2 / b ^ i)) := by positivity
    calc
      _ ≤ c * ((b ^ m) ^ 2 / b ^ i) := by
        simpa only [c, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
      _ ≤ _ := by
        rw [show c * ((1 + ((i - m : ℕ) : ℝ)) * (b ^ m) ^ 2 / b ^ i) =
          (c * ((b ^ m) ^ 2 / b ^ i)) * (1 + ((i - m : ℕ) : ℝ)) by ring]
        exact le_mul_of_one_le_right hx (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hsum : err ≤ c * (8 * b ^ m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (coupling_link_scale_sum hb m M) hc)
    rw [mul_add, mul_add]
    refine herr.trans ?_
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ M + 1)]
    linarith only [hbare, hleft, hright]
  let D := 1 + log (2 + R) + log b
  have hden : 0 < t + log (2 + ρ) :=
    add_pos_of_pos_of_nonneg ht₀ (log_nonneg (by linarith))
  have hi : (t + (m : ℝ))⁻¹ ≤ D / (t + log (2 + ρ)) := by
    rw [← one_div]
    exact (div_le_div_iff₀ hm₀ hden).2
      (by simpa only [one_mul, mul_comm] using torus_log_bound hb ht hR hρ m hρhi)
  calc
    _ ≤ c * (8 * b ^ m) := hsum
    _ ≤ c * (8 * (R * ρ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρlo (by norm_num)) hc
    _ = (8 * A * K * R * ρ) * (t + m)⁻¹ := by dsimp only [c]; ring
    _ ≤ (8 * A * K * R * ρ) * (D / (t + log (2 + ρ))) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by dsimp only [D]; ring

end Phi44.Proofs
