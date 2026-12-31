module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# c.exit, real analysis: the log bound, sums of exponentially small terms, and one step of the clock

Step 1 of the proof of Corollary 4.8 (04:283-300) for one step, with `Φ(x) = x - t log x`.
-/

public section

namespace YMFlow.M2.Proofs.Exit

/-- `T log y ≤ η y + c` for every `y > 0` (from `log x ≤ x - 1` at `x = λ y`). -/
theorem log_le_lin (T η : ℝ) (hT : 0 ≤ T) (hη : 0 < η) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y : ℝ, 0 < y → T * Real.log y ≤ η * y + c := by
  have hl0 : 0 < η / (T + 1) := by positivity
  refine ⟨max (T * (-1 - Real.log (η / (T + 1)))) 0, le_max_right _ _, fun y hy => ?_⟩
  have h1 : Real.log (η / (T + 1) * y) = Real.log (η / (T + 1)) + Real.log y :=
    Real.log_mul hl0.ne' hy.ne'
  have h2 : Real.log (η / (T + 1) * y) ≤ η / (T + 1) * y - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h3 : T * (η / (T + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : T * Real.log y ≤ T * (η / (T + 1) * y - 1 - Real.log (η / (T + 1))) :=
    mul_le_mul_of_nonneg_left (by linarith) hT
  have h5 : T * (η / (T + 1)) * y ≤ η * y := mul_le_mul_of_nonneg_right h3 hy.le
  have h6 := le_max_left (T * (-1 - Real.log (η / (T + 1)))) 0
  have h7 : T * (η / (T + 1) * y - 1 - Real.log (η / (T + 1))) =
      T * (η / (T + 1)) * y + T * (-1 - Real.log (η / (T + 1))) := by ring
  linarith

/-- Partial sums of terms bounded by `C e^{-ri}`, `r > 0`, are bounded. -/
theorem sum_bdd_of_exp (u : ℕ → ℝ) (C r : ℝ) (hr : 0 < r)
    (hu : ∀ i : ℕ, |u i| ≤ C * Real.exp (-(r * i))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, |∑ i ∈ Finset.range m, u i| ≤ B := by
  have hx0 : 0 < Real.exp (-r) := Real.exp_pos _
  have hx1 : Real.exp (-r) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hx2 : 0 < 1 - Real.exp (-r) := by linarith
  refine ⟨|C| * (1 - Real.exp (-r))⁻¹, by positivity, fun m => ?_⟩
  have hgeom : ∑ i ∈ Finset.range m, Real.exp (-r) ^ i ≤ (1 - Real.exp (-r))⁻¹ := by
    have hS := geom_sum_mul_neg (Real.exp (-r)) m
    rw [← one_div, le_div_iff₀ hx2]
    have := pow_pos hx0 m
    linarith
  calc |∑ i ∈ Finset.range m, u i| ≤ ∑ i ∈ Finset.range m, |u i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range m, |C| * Real.exp (-r) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have e : Real.exp (-(r * i)) = Real.exp (-r) ^ i := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        calc |u i| ≤ C * Real.exp (-(r * i)) := hu i
          _ ≤ |C| * Real.exp (-(r * i)) :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
          _ = |C| * Real.exp (-r) ^ i := by rw [e]
    _ = |C| * ∑ i ∈ Finset.range m, Real.exp (-r) ^ i := by rw [Finset.mul_sum]
    _ ≤ |C| * (1 - Real.exp (-r))⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (abs_nonneg C)

/-- **One step of the clock** (04:288-295): if `y ≥ Y₀` and
`|y' - y + K + tK/y| ≤ C_Y/y²`, then `y/2 ≤ y' ≤ y` and
`|Φ(y') - Φ(y) + K| ≤ A (1/y' - 1/y)` for `Φ(x) = x - t log x`. -/
theorem step_core (Kb t CY : ℝ) (hK : 0 < Kb) (hC : 0 < CY) :
    ∃ Y0 A : ℝ, 2 ≤ Y0 ∧ 0 ≤ A ∧ ∀ y y' : ℝ, Y0 ≤ y →
      |y' - y + Kb + t * Kb / y| ≤ CY / y ^ 2 →
      y / 2 ≤ y' ∧ y' ≤ y ∧
        |(y' - t * Real.log y') - (y - t * Real.log y) + Kb| ≤ A * (1 / y' - 1 / y) := by
  have hT : 0 ≤ |t| := abs_nonneg t
  have hCK : 0 ≤ 4 * CY / Kb := by positivity
  refine ⟨4 * |t| + 4 * CY / Kb + 3 * Kb + 2,
    2 * (CY + |t| * CY + |t| ^ 2 * Kb + 5 * |t| * Kb ^ 2) / Kb, by linarith, by positivity,
    fun y y' hy h => ?_⟩
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : |t * Kb / y| ≤ Kb / 4 := by
    rw [abs_div, abs_mul, abs_of_pos hK, abs_of_pos hy0, div_le_iff₀ hy0]
    have : |t| ≤ y / 4 := by linarith
    have := mul_le_mul_of_nonneg_right this hK.le
    linarith
  have h2 : CY / y ^ 2 ≤ Kb / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : 4 * CY / Kb ≤ y := by linarith
    rw [div_le_iff₀ hK] at h4
    have := mul_le_mul_of_nonneg_right hy1 (by positivity : 0 ≤ Kb * y)
    linarith
  have hr := abs_le.mp h
  have h1' := abs_le.mp h1
  have hdlo : -(3 * Kb / 2) ≤ y' - y := by linarith
  have hdhi : y' - y ≤ -(Kb / 2) := by linarith
  have hy'lo : y / 2 ≤ y' := by linarith
  have hy'0 : 0 < y' := by linarith
  refine ⟨hy'lo, by linarith, ?_⟩
  -- reciprocals
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / y := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = 1 / y' := ⟨_, rfl⟩
  rw [← hw, ← hw']
  have hw0 : 0 < w := by rw [hw]; positivity
  have hw'0 : 0 < w' := by rw [hw']; positivity
  have hw1 : w ≤ 1 := by rw [hw, div_le_one hy0]; exact hy1
  have hyw : y * w = 1 := by rw [hw]; field_simp
  have hyw' : y' * w' = 1 := by rw [hw']; field_simp
  have hww' : w ≤ w' := by rw [hw, hw']; exact one_div_le_one_div_of_le hy'0 (by linarith)
  have hw'2 : w' ≤ 2 * w := by
    have e1 : y * (w * w') = w' := by rw [show y * (w * w') = (y * w) * w' by ring, hyw, one_mul]
    have e2 : y' * (w * w') = w := by
      rw [show y' * (w * w') = (y' * w') * w by ring, hyw', one_mul]
    have := mul_le_mul_of_nonneg_right hy'lo (by positivity : 0 ≤ w * w')
    linarith
  have hdiff : w - w' = (y' - y) * w * w' := by linear_combination (-w) * hyw' + w' * hyw
  -- the logarithms
  have hL1 : Real.log y' - Real.log y ≤ (y' - y) * w := by
    have := Real.log_le_sub_one_of_pos (div_pos hy'0 hy0)
    rw [Real.log_div hy'0.ne' hy0.ne'] at this
    have e : y' / y - 1 = (y' - y) * w := by rw [hw]; field_simp
    linarith
  have hL2 : (y' - y) * w' ≤ Real.log y' - Real.log y := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hy'0 hy0)
    rw [Real.log_div hy'0.ne' hy0.ne', inv_div] at this
    have e : 1 - y / y' = (y' - y) * w' := by rw [hw']; field_simp
    linarith
  -- the four terms
  have hrw : |y' - y + Kb + t * Kb * w| ≤ CY * w ^ 2 := by
    have e1 : t * Kb * w = t * Kb / y := by rw [hw]; ring
    have e2 : CY * w ^ 2 = CY / y ^ 2 := by rw [hw]; ring
    rw [e1, e2]; exact h
  have hg0 : 0 ≤ (y' - y) * w - (Real.log y' - Real.log y) := by linarith
  have hg1 : (y' - y) * w - (Real.log y' - Real.log y) ≤ 5 * Kb ^ 2 * w ^ 2 := by
    have e : (y' - y) * w - (y' - y) * w' = (y' - y) ^ 2 * (w * w') := by
      rw [← mul_sub, hdiff]; ring
    have hd2 : (y' - y) ^ 2 ≤ 9 / 4 * Kb ^ 2 := by
      have := sq_le_sq' (by linarith : -(3 * Kb / 2) ≤ y' - y) (by linarith : y' - y ≤ 3 * Kb / 2)
      calc (y' - y) ^ 2 ≤ (3 * Kb / 2) ^ 2 := this
        _ = 9 / 4 * Kb ^ 2 := by ring
    have hww : w * w' ≤ 2 * w ^ 2 := by
      have := mul_le_mul_of_nonneg_left hw'2 hw0.le
      calc w * w' ≤ w * (2 * w) := this
        _ = 2 * w ^ 2 := by ring
    have : (y' - y) ^ 2 * (w * w') ≤ 9 / 4 * Kb ^ 2 * (2 * w ^ 2) :=
      mul_le_mul hd2 hww (by positivity) (by positivity)
    have : 0 ≤ Kb ^ 2 * w ^ 2 := by positivity
    linarith
  have p2 : |t * (y' - y + Kb + t * Kb * w) * w| ≤ |t| * (CY * w ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hw0, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hT
    have : |y' - y + Kb + t * Kb * w| * w ≤ |y' - y + Kb + t * Kb * w| :=
      mul_le_of_le_one_right (abs_nonneg _) hw1
    linarith
  have p3 : t ^ 2 * Kb * w ^ 2 = |t| ^ 2 * Kb * w ^ 2 := by rw [sq_abs]
  have p4 : |t * ((y' - y) * w - (Real.log y' - Real.log y))| ≤ |t| * (5 * Kb ^ 2 * w ^ 2) := by
    rw [abs_mul, abs_of_nonneg hg0]
    exact mul_le_mul_of_nonneg_left hg1 hT
  have key : (y' - t * Real.log y') - (y - t * Real.log y) + Kb =
      (y' - y + Kb + t * Kb * w) - t * (y' - y + Kb + t * Kb * w) * w + t ^ 2 * Kb * w ^ 2 +
        t * ((y' - y) * w - (Real.log y' - Real.log y)) := by ring
  have hE : |(y' - t * Real.log y') - (y - t * Real.log y) + Kb| ≤
      (CY + |t| * CY + |t| ^ 2 * Kb + 5 * |t| * Kb ^ 2) * w ^ 2 := by
    rw [key]
    have a1 := abs_le.mp hrw
    have a2 := abs_le.mp p2
    have a4 := abs_le.mp p4
    have a3 : 0 ≤ |t| ^ 2 * Kb * w ^ 2 := by positivity
    have e : (CY + |t| * CY + |t| ^ 2 * Kb + 5 * |t| * Kb ^ 2) * w ^ 2 =
        CY * w ^ 2 + |t| * (CY * w ^ 2) + |t| ^ 2 * Kb * w ^ 2 + |t| * (5 * Kb ^ 2 * w ^ 2) := by
      ring
    rw [abs_le, e]; constructor <;> linarith
  have hw2 : Kb / 2 * w ^ 2 ≤ w' - w := by
    have : w' - w = -(y' - y) * w * w' := by linarith
    rw [this]
    have hpos : 0 ≤ w * w' := by positivity
    have h1 : Kb / 2 * (w * w') ≤ -(y' - y) * (w * w') :=
      mul_le_mul_of_nonneg_right (by linarith) hpos
    have h2 : w ^ 2 ≤ w * w' := by rw [sq]; exact mul_le_mul_of_nonneg_left hww' hw0.le
    have h3 : Kb / 2 * w ^ 2 ≤ Kb / 2 * (w * w') := mul_le_mul_of_nonneg_left h2 (by positivity)
    have e : -(y' - y) * w * w' = -(y' - y) * (w * w') := by ring
    linarith
  have hA1 : 0 ≤ CY + |t| * CY + |t| ^ 2 * Kb + 5 * |t| * Kb ^ 2 := by positivity
  calc |(y' - t * Real.log y') - (y - t * Real.log y) + Kb|
      ≤ (CY + |t| * CY + |t| ^ 2 * Kb + 5 * |t| * Kb ^ 2) * w ^ 2 := hE
    _ = 2 * (CY + |t| * CY + |t| ^ 2 * Kb + 5 * |t| * Kb ^ 2) / Kb * (Kb / 2 * w ^ 2) := by
        field_simp
    _ ≤ 2 * (CY + |t| * CY + |t| ^ 2 * Kb + 5 * |t| * Kb ^ 2) / Kb * (w' - w) :=
        mul_le_mul_of_nonneg_left hw2 (by positivity)

end YMFlow.M2.Proofs.Exit
