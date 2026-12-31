module

public import SigmaModel.Proofs.Cost.LabelTwo.Scales

/-! Summation of the normalized stages, L4900–L4911. -/

public section

namespace SigmaModel.CostLabelTwo

theorem area_ratio (L : ℝ) (hL : 0 < L) {i k : ℕ} (hi : i ≤ k) :
    L ^ k * L ^ i = (L ^ k) ^ 2 * L⁻¹ ^ (k - i) := by
  have he : L ^ k = L ^ i * L ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [inv_pow, ← div_eq_mul_inv]
  apply (eq_div_iff (pow_ne_zero _ hL.ne')).2
  rw [mul_assoc, ← he, pow_two]

/-- A uniform normalized budget for the double sum and the unseparated contribution. -/
theorem normalized_sums (L : ℕ) (hL : 2 ≤ L) (c : ℝ) (hc : 0 ≤ c) :
    ∃ S G : ℝ, 0 ≤ S ∧ 0 ≤ G ∧
      (∀ k, (∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (i + 1),
        (L : ℝ)⁻¹ ^ (k - i) * (1 + (k - l : ℕ) : ℝ) ^ (1 + c) *
          (if l = i then 1 else (1 + (k - l : ℕ) : ℝ) ^ (-(c + 4)))) ≤ S) ∧
      (∀ k : ℕ, (L : ℝ)⁻¹ ^ k * (1 + (k : ℝ)) ^ (1 + c) ≤ G) := by
  obtain ⟨G, T, hG, hT, hpol, htail, hsingle, hgeom⟩ := scaleSums L hL c hc
  refine ⟨G + T * G, G, by positivity, hG, ?_, hsingle⟩
  intro k
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have he (i : ℕ) (hi : i ≤ k) :
      (∑ l ∈ Finset.range (i + 1),
        (L : ℝ)⁻¹ ^ (k - i) * (1 + (k - l : ℕ) : ℝ) ^ (1 + c) *
          (if l = i then 1 else (1 + (k - l : ℕ) : ℝ) ^ (-(c + 4)))) =
      (L : ℝ)⁻¹ ^ (k - i) * (1 + (k - i : ℕ) : ℝ) ^ (1 + c) +
        (L : ℝ)⁻¹ ^ (k - i) *
          ∑ l ∈ Finset.range i, (1 + (k - l : ℕ) : ℝ) ^ (-3 : ℝ) := by
    rw [Finset.sum_range_succ, add_comm, ite_eq_left rfl, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hl)), mul_assoc,
      ← Real.rpow_add (by positivity)]
    congr 2
    ring
  calc
    _ = ∑ i ∈ Finset.range (k + 1),
        ((L : ℝ)⁻¹ ^ (k - i) * (1 + (k - i : ℕ) : ℝ) ^ (1 + c) +
        (L : ℝ)⁻¹ ^ (k - i) * ∑ l ∈ Finset.range i,
          (1 + (k - l : ℕ) : ℝ) ^ (-3 : ℝ)) :=
      Finset.sum_congr rfl fun i hi => he i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ ≤ ∑ i ∈ Finset.range (k + 1),
        ((L : ℝ)⁻¹ ^ (k - i) * (1 + (k - i : ℕ) : ℝ) ^ (1 + c) +
          (L : ℝ)⁻¹ ^ (k - i) * T) :=
      Finset.sum_le_sum fun i hi => add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (htail k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
          (by positivity))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ T]
      exact add_le_add (hpol k) (mul_le_mul_of_nonneg_left (hgeom k) hT)

end SigmaModel.CostLabelTwo
