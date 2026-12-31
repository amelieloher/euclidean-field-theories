module

public import SigmaModel.Statements.Stiff.ClockSteps
import SigmaModel.Proofs.Stiff.BufferGeometry.PowerSums

/-! The compact clock sum and reciprocal variation bounds, P2:L3036–3037 and P2:L3482–3485. -/

public section

namespace SigmaModel.CompactClockSums

private theorem model_power_sum {J i : ℕ} (hi : i ≤ J) {H p : ℝ}
    (hH : 1 ≤ H) (hp : 1 < p) :
    (∑ j ∈ Finset.range (i + 1), (H + (J - j : ℕ)) ^ (-p)) ≤
      (1 + 1 / (p - 1)) * (H + (J - i : ℕ)) ^ (1 - p) := by
  let x : ℝ := H + (J - i : ℕ)
  have hx : 1 ≤ x := hH.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have he : (∑ j ∈ Finset.range (i + 1), (H + (J - j : ℕ)) ^ (-p)) =
      ∑ j ∈ Finset.range (i + 1), (x + j) ^ (-p) := by
    rw [← Finset.sum_range_reflect (fun j => (H + (J - j : ℕ)) ^ (-p))]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show J - (i + 1 - 1 - j) = J - i + j by omega, Nat.cast_add]
    simp only [x, add_assoc]
  rw [he]
  have hxpow := Real.rpow_le_rpow_of_exponent_le hx (show -p ≤ 1 - p by linarith)
  calc
    _ ≤ x ^ (-p) + x ^ (1 - p) / (p - 1) := sum_range_add_rpow_le (by linarith) hp i
    _ ≤ x ^ (1 - p) + x ^ (1 - p) / (p - 1) := add_le_add_left hxpow _
    _ = _ := by ring

private theorem power_sum_le {J i : ℕ} (hi : i ≤ J) {H C p : ℝ}
    (hH : 1 ≤ H) (hC : 0 < C) (hp : 1 < p) (b : ℕ → ℝ)
    (hlower : ∀ j ≤ J, (H + (J - j : ℕ)) / C ≤ b j)
    (hupper : b i ≤ C * (H + (J - i : ℕ))) :
    (∑ j ∈ Finset.range (i + 1), (b j) ^ (-p)) ≤
      (C ^ (-p))⁻¹ * (1 + 1 / (p - 1)) * (C ^ (1 - p))⁻¹ * (b i) ^ (1 - p) := by
  let d : ℕ → ℝ := fun j => H + (J - j : ℕ)
  have hd (j : ℕ) : 0 < d j := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) (J - j)]
  have hendpoint : (d i) ^ (1 - p) ≤ (b i) ^ (1 - p) * (C ^ (1 - p))⁻¹ := by
    have hbid : b i / C ≤ d i := (div_le_iff₀ hC).mpr (by simpa [mul_comm C] using hupper)
    have hbi : 0 < b i := (div_pos (hd i) hC).trans_le (hlower i hi)
    have hr := Real.rpow_le_rpow_of_nonpos (div_pos hbi hC) hbid (by linarith : 1 - p ≤ 0)
    rw [Real.div_rpow hbi.le hC.le] at hr
    simpa only [div_eq_mul_inv] using hr
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), (d j) ^ (-p) * (C ^ (-p))⁻¹ := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ J := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi
      have hr := Real.rpow_le_rpow_of_nonpos (div_pos (hd j) hC) (hlower j hj')
        (by linarith : -p ≤ 0)
      rw [Real.div_rpow (hd j).le hC.le] at hr
      simpa only [div_eq_mul_inv] using hr
    _ ≤ ((1 + 1 / (p - 1)) * (d i) ^ (1 - p)) * (C ^ (-p))⁻¹ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (model_power_sum hi hH hp) (by positivity)
    _ ≤ ((1 + 1 / (p - 1)) * ((b i) ^ (1 - p) * (C ^ (1 - p))⁻¹)) * (C ^ (-p))⁻¹ := by
      have hp' : 0 < p - 1 := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hendpoint (by positivity)) (by positivity)
    _ = _ := by ring

private theorem reciprocal_variation_le {J i : ℕ} (hi : i ≤ J) {H C : ℝ}
    (hH : 1 ≤ H) (hC : 0 < C) (b : ℕ → ℝ)
    (hlower : ∀ j ≤ J, (H + (J - j : ℕ)) / C ≤ b j)
    (hupper : b i ≤ C * (H + (J - i : ℕ)))
    (hinc : ∀ j < J, |b (j + 1) - b j| ≤ C) :
    (∑ j ∈ Finset.range i, |(b (j + 1))⁻¹ - (b j)⁻¹|) ≤ C ^ 4 / b i := by
  let d : ℕ → ℝ := fun j => H + (J - j : ℕ)
  have hd (j : ℕ) : 0 < d j := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) (J - j)]
  have hb (j : ℕ) (hj : j ≤ J) : 0 < b j := (div_pos (hd j) hC).trans_le (hlower j hj)
  have hterm (j : ℕ) (hj : j < i) :
      |(b (j + 1))⁻¹ - (b j)⁻¹| ≤ C ^ 3 * ((d (j + 1))⁻¹ - (d j)⁻¹) := by
    have hjJ := hj.trans_le hi
    have hj₁ := Nat.succ_le_of_lt hjJ
    have hstep : d j = d (j + 1) + 1 := by
      dsimp [d]
      rw [show J - j = J - (j + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, add_assoc]
    have habs : |(b (j + 1))⁻¹ - (b j)⁻¹| =
        |b (j + 1) - b j| / (b (j + 1) * b j) := by
      rw [show (b (j + 1))⁻¹ - (b j)⁻¹ = (b j - b (j + 1)) / (b (j + 1) * b j) by
        field_simp [(hb j hjJ.le).ne', (hb (j + 1) hj₁).ne'],
        abs_div, abs_of_pos (mul_pos (hb (j + 1) hj₁) (hb j hjJ.le)), abs_sub_comm]
    have hprod : d (j + 1) * d j / C ^ 2 ≤ b (j + 1) * b j := by
      rw [pow_two, ← div_mul_div_comm]
      exact mul_le_mul (hlower (j + 1) hj₁) (hlower j hjJ.le)
        (div_pos (hd j) hC).le (hb (j + 1) hj₁).le
    have hinv : (d (j + 1))⁻¹ - (d j)⁻¹ = 1 / (d (j + 1) * d j) := by
      field_simp [(hd (j + 1)).ne', (hd j).ne']
      linarith
    calc
      _ ≤ C / (b (j + 1) * b j) := by
        rw [habs]
        exact div_le_div_of_nonneg_right (hinc j hjJ) (mul_pos (hb (j + 1) hj₁) (hb j hjJ.le)).le
      _ ≤ C / (d (j + 1) * d j / C ^ 2) :=
        div_le_div_of_nonneg_left hC.le (by positivity) hprod
      _ = _ := by rw [hinv]; field_simp
  calc
    _ ≤ ∑ j ∈ Finset.range i, C ^ 3 * ((d (j + 1))⁻¹ - (d j)⁻¹) :=
      Finset.sum_le_sum fun j hj => hterm j (Finset.mem_range.mp hj)
    _ = C ^ 3 * ((d i)⁻¹ - (d 0)⁻¹) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => (d j)⁻¹)]
    _ ≤ C ^ 3 / d i := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ ≤ C ^ 3 / (b i / C) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos (hb i hi) hC)
        ((div_le_iff₀ hC).mpr (by simpa [d, mul_comm C] using hupper))
    _ = _ := by field_simp

end SigmaModel.CompactClockSums

namespace SigmaModel

open CompactClockSums

theorem CompactClockSums.proof : CompactClockSums.Stmt := by
  intro _ _ _ _ C hC p hp
  let P := (C ^ (-p))⁻¹ * (1 + 1 / (p - 1)) * (C ^ (1 - p))⁻¹
  refine ⟨max P (C ^ 4), (pow_pos hC 4).trans_le (le_max_right _ _), ?_⟩
  intro J H hH b hbounds hinc i hi
  have hlower (j : ℕ) (hj : j ≤ J) := (hbounds j hj).2.1
  have hupper := (hbounds i hi).2.2
  have hbi : 0 < b i := zero_lt_one.trans_le (hH.trans (hbounds i hi).1)
  constructor
  · exact (power_sum_le hi hH hC hp b hlower hupper).trans
      (mul_le_mul_of_nonneg_right (le_max_left P (C ^ 4)) (Real.rpow_nonneg hbi.le _))
  · exact (reciprocal_variation_le hi hH hC b hlower hupper hinc).trans
      (div_le_div_of_nonneg_right (le_max_right P (C ^ 4)) hbi.le)

end SigmaModel
