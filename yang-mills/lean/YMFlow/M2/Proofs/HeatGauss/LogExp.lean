module

public import YMFlow.M2.Proofs.HeatGauss.Series

/-!
# x.heatgauss, helper: `-log(exp(-y)) = y` for truncated power series

`expS y n = Σ_{v ≤ n} (-1)^v/v! y^v` and, for `y` without constant term, `logS (expS y n) (n+1) ≡ y` modulo
`X^{n+1}`: the derivative of the difference is divisible by `X^n` (`derivation_logS`).
-/

public section

noncomputable section

open Finset PowerSeries

namespace YMFlow.M2.Proofs.HeatGauss

variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- The truncated `exp(-y)`. -/
@[expose] def expS (y : PowerSeries S) (n : ℕ) : PowerSeries S :=
  ∑ v ∈ range (n + 1), ((-1) ^ v / v.factorial : ℚ) • y ^ v

theorem constantCoeff_expS (y : PowerSeries S) (hy : constantCoeff y = 0) (n : ℕ) :
    constantCoeff (expS y n) = 1 := by
  unfold expS
  rw [map_sum, Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun v _ => by rw [map_rat_smul, map_pow, hy, zero_pow (by omega), smul_zero]]
  simp

theorem derivative_expS (y : PowerSeries S) (n : ℕ) :
    derivative S (expS y n) = -((expS y n - ((-1) ^ n / n.factorial : ℚ) • y ^ n) * derivative S y) := by
  have h1 : expS y n - ((-1) ^ n / n.factorial : ℚ) • y ^ n =
      ∑ v ∈ range n, ((-1) ^ v / v.factorial : ℚ) • y ^ v := by
    unfold expS; rw [Finset.sum_range_succ, add_sub_cancel_right]
  rw [h1]
  unfold expS
  rw [map_sum, Finset.sum_range_succ', Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  simp only [pow_zero, map_rat_smul, Derivation.map_one_eq_zero, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Derivation.leibniz_pow, show w + 1 - 1 = w by omega, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_eq_mul]
  have hc : ((-1) ^ (w + 1) / ((w + 1).factorial : ℚ) : ℚ) * ((w + 1 : ℕ) : ℚ) =
      -((-1) ^ w / (w.factorial : ℚ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
    ring
  rw [hc, neg_smul, smul_mul_assoc]

omit [Algebra ℚ S] in
theorem X_dvd_of_constantCoeff {f : PowerSeries S} (h : constantCoeff f = 0) : X ∣ f :=
  X_dvd_iff.2 h

theorem X_pow_succ_dvd (F : PowerSeries S) (n : ℕ) (h0 : constantCoeff F = 0)
    (hd : X ^ n ∣ derivative S F) : X ^ (n + 1) ∣ F := by
  rw [X_pow_dvd_iff] at hd ⊢
  intro m hm
  rcases m with _ | m
  · simpa using h0
  · have h := hd m (by omega)
    rw [coeff_derivative] at h
    have hinv : ((m : S) + 1) * algebraMap ℚ S ((m : ℚ) + 1)⁻¹ = 1 := by
      rw [show ((m : S) + 1) = algebraMap ℚ S ((m : ℚ) + 1) by simp, ← map_mul,
        mul_inv_cancel₀ (by positivity), map_one]
    calc coeff (m + 1) F = coeff (m + 1) F * ((m : S) + 1) * algebraMap ℚ S ((m : ℚ) + 1)⁻¹ := by
          rw [mul_assoc, hinv, mul_one]
      _ = 0 := by rw [h, zero_mul]

theorem logS_expS (y : PowerSeries S) (hy : constantCoeff y = 0) (n : ℕ) :
    X ^ (n + 1) ∣ logS (expS y n) (n + 1) - y := by
  set E := expS y n
  have hE : constantCoeff E = 1 := constantCoeff_expS y hy n
  have hXy : X ∣ y := X_dvd_of_constantCoeff hy
  have hX1 : X ∣ 1 - E := X_dvd_of_constantCoeff (by rw [map_sub, hE, map_one, sub_self])
  apply X_pow_succ_dvd
  · unfold logS
    rw [map_sub, hy, sub_zero, map_sum]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [map_rat_smul, map_pow, map_sub, hE, map_one, sub_self,
      zero_pow (by simp only [mem_Icc] at hr; omega), smul_zero]
  · rw [map_sub, derivation_logS, derivative_expS]
    have e : -(geomS E (n + 1) * -((E - ((-1) ^ n / n.factorial : ℚ) • y ^ n) * derivative S y)) -
        derivative S y = (geomS E (n + 1) * E - 1) * derivative S y -
          geomS E (n + 1) * (((-1) ^ n / n.factorial : ℚ) • y ^ n) * derivative S y := by ring
    rw [e, geomS_mul]
    refine dvd_sub (Dvd.dvd.mul_right ?_ _) (Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ _) _)
    · exact (dvd_neg).2 ((pow_dvd_pow X (Nat.le_succ n)).trans (pow_dvd_pow_of_dvd hX1 _))
    · rw [Algebra.smul_def]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXy n) _

end YMFlow.M2.Proofs.HeatGauss
