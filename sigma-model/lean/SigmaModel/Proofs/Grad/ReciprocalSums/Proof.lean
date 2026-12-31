module

public import SigmaModel.Statements.Grad.Product
import SigmaModel.Proofs.Stiff.BufferGeometry.ClockSums

/-!
# GradReciprocalSums

P2:L3482–3486. Apply the compact clock's integral comparison and reciprocal
variation estimates after rescaling the stiffnesses by the comparison constant.
-/

public section

namespace SigmaModel.GradReciprocalSums

private theorem rescaled_clock_bounds {J : ℕ} {H B : ℝ} {b : ℕ → ℝ}
    (hH : 1 ≤ H) (hB : 1 ≤ B)
    (hb : ∀ j ≤ J, (H + (J - j : ℕ)) / B ≤ b j ∧ b j ≤ B * (H + (J - j : ℕ))) :
    ∀ j ≤ J, H ≤ B * b j ∧
      (H + (J - j : ℕ)) / B ^ 2 ≤ B * b j ∧ B * b j ≤ B ^ 2 * (H + (J - j : ℕ)) := by
  intro j hj
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨hlower, hupper⟩ := hb j hj
  have hHd : H ≤ H + (J - j : ℕ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hd : H + (J - j : ℕ) ≤ B * b j := by
    simpa only [mul_comm (b j) B] using (div_le_iff₀ hBpos).mp hlower
  refine ⟨hHd.trans hd, (div_le_self ?_ (one_le_pow₀ hB)).trans hd, ?_⟩
  · exact (zero_le_one.trans hH).trans hHd
  · rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left hupper hBpos.le

end SigmaModel.GradReciprocalSums

namespace SigmaModel

/-- The inverse-power sum and the reciprocal variation along a stiffness prefix. -/
theorem GradReciprocalSums.proof : GradReciprocalSums.Stmt := by
  intro B p hB hp
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨A, hA, hclock⟩ :=
    CompactClockSums.proof 3 2 le_rfl le_rfl (B ^ 2) (pow_pos hBpos _) p hp
  refine ⟨B * A, mul_pos hBpos hA, ?_⟩
  intro J H b hH hb hinc i hi
  have hinc' (j : ℕ) (hj : j < J) : |B * b (j + 1) - B * b j| ≤ B ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hBpos, pow_two]
    exact mul_le_mul_of_nonneg_left (hinc j hj) hBpos.le
  obtain ⟨hpow, hvar⟩ := hclock J H hH (fun j => B * b j)
    (GradReciprocalSums.rescaled_clock_bounds hH hB hb) hinc' i hi
  have hbpos (j : ℕ) (hj : j ≤ J) : 0 < b j :=
    (div_pos (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hH) (Nat.cast_nonneg _))
      hBpos).trans_le (hb j hj).1
  constructor
  · calc
      (∑ j ∈ Finset.range i, b j ^ (-p)) ≤ ∑ j ∈ Finset.range (i + 1), b j ^ (-p) := by
        rw [Finset.sum_range_succ]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (hbpos i hi).le _)
      _ = B ^ p * (∑ j ∈ Finset.range (i + 1), (B * b j) ^ (-p)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjJ : j ≤ J := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi
        rw [Real.mul_rpow hBpos.le (hbpos j hjJ).le, ← mul_assoc,
          ← Real.rpow_add hBpos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ B ^ p * (A * (B * b i) ^ (1 - p)) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hBpos.le _)
      _ = B * A * b i ^ (1 - p) := by
        rw [Real.mul_rpow hBpos.le (hbpos i hi).le]
        calc
          _ = (B ^ p * B ^ (1 - p)) * (A * b i ^ (1 - p)) := by ring
          _ = _ := by
            rw [← Real.rpow_add hBpos, show p + (1 - p) = 1 by ring, Real.rpow_one, mul_assoc]
  · calc
      (∑ j ∈ Finset.range i, |(b (j + 1))⁻¹ - (b j)⁻¹|) =
          B * (∑ j ∈ Finset.range i, |(B * b (j + 1))⁻¹ - (B * b j)⁻¹|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm B (b (j + 1)), mul_comm B (b j), mul_inv_rev, mul_inv_rev,
          ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hBpos), ← mul_assoc,
          mul_inv_cancel₀ hBpos.ne', one_mul]
      _ ≤ B * (A / (B * b i)) := mul_le_mul_of_nonneg_left hvar hBpos.le
      _ = A / b i := by rw [← mul_div_assoc, mul_div_mul_left _ _ hBpos.ne']
      _ ≤ B * A / b i :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left hA.le hB) (hbpos i hi).le

end SigmaModel
