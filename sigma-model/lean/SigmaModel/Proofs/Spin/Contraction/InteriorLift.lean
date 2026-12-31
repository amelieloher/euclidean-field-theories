module

public import SigmaModel.Proofs.Spin.Contraction.PeriodWeights

/-!
# Interior centered lifts on an auxiliary period

L3332 and L3443. For a reference block in the inner quarter of the square,
the difference of the centered lifts is at most three times the
periodic displacement.
-/

public section

namespace SigmaModel.SpinContraction

private theorem lift_coord_abs_le {m : ℕ} [NeZero m] (y : ZMod m) :
    |(y.valMinAbs : ℝ)| ≤ (m : ℝ) / 2 := by
  have H := ZMod.valMinAbs_mem_Ioc y
  have h₁ : -(m : ℤ) < y.valMinAbs * 2 := H.1
  have h₂ : y.valMinAbs * 2 ≤ (m : ℤ) := H.2
  have h₁' : -(m : ℝ) < (y.valMinAbs : ℝ) * 2 := by exact_mod_cast h₁
  have h₂' : (y.valMinAbs : ℝ) * 2 ≤ (m : ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem interior_coord_le {m : ℕ} [NeZero m] (a b : ZMod m)
    (ha : |(a.valMinAbs : ℝ)| ≤ (m : ℝ) / 4) :
    |(b.valMinAbs : ℝ) - a.valMinAbs| ≤ 3 * |((b - a).valMinAbs : ℝ)| := by
  let z := b.valMinAbs - a.valMinAbs
  let d := (b - a).valMinAbs
  have he : (z : ℝ) = (b.valMinAbs : ℝ) - a.valMinAbs := Int.cast_sub _ _
  have hd : |(d : ℝ)| ≤ (m : ℝ) / 2 := lift_coord_abs_le (b - a)
  have hz : |(z : ℝ)| ≤ 3 * (m : ℝ) / 4 := by
    dsimp only [z]
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith [lift_coord_abs_le b])
  have hcast : (z : ZMod m) = d := by
    simp [z, d, ZMod.coe_valMinAbs]
  by_cases h : z = d
  · rw [← he]
    change |(z : ℝ)| ≤ 3 * |(d : ℝ)|
    rw [h]
    linarith [abs_nonneg (d : ℝ)]
  have hdiv : (m : ℤ) ∣ z - d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    rw [Int.cast_sub, hcast, sub_self])
  obtain ⟨k, hk⟩ := hdiv
  have hk₀ : k ≠ 0 := by
    intro he
    simp [he] at hk
    exact h (sub_eq_zero.mp hk)
  have hmd : (m : ℝ) ≤ |(z : ℝ) - d| := by
    have H : |(z - d : ℤ)| ≥ (m : ℤ) := by
      rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs hk₀)
    exact_mod_cast H
  have hd' : (m : ℝ) / 4 ≤ |(d : ℝ)| := by
    linarith only [hmd, hz, abs_sub (z : ℝ) d]
  rw [← he]
  change |(z : ℝ)| ≤ 3 * |(d : ℝ)|
  linarith only [hd', hz]

/-- Euclidean distances of centered lifts have a uniform bound away from the seam. -/
theorem interior_lift_distance {m : ℕ} [NeZero m] (a b : Site m m)
    (ha : ∀ i : Fin 2, |(((Periods.square m m).lift a) i : ℝ)| ≤ (m : ℝ) / 4) :
    euclNorm ((Periods.square m m).lift b - (Periods.square m m).lift a) ≤
      3 * (Periods.square m m).dist a b := by
  rw [square_dist_eq_lift]
  unfold euclNorm
  have h (i : Fin 2) :
      |(((Periods.square m m).lift b) i : ℝ) - ((Periods.square m m).lift a) i| ≤
        3 * |(((Periods.square m m).lift (b - a)) i : ℝ)| := by
    fin_cases i
    · exact interior_coord_le a.1 b.1 (ha 0)
    · exact interior_coord_le a.2 b.2 (ha 1)
  have H₀ := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have H₁ := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  rw [mul_pow, sq_abs, sq_abs] at H₀ H₁
  simp only [Pi.sub_apply, Int.cast_sub]
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_mul (sq_nonneg (3 : ℝ))]
  apply Real.sqrt_le_sqrt
  nlinarith only [H₀, H₁]

end SigmaModel.SpinContraction

