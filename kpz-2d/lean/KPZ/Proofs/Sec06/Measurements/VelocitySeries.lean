module

public import KPZ.Defs.WeakExpansion
import KPZ.Proofs.Foundations.WeakCoordinate.RescaledPower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Bounds

/-! Running-coupling substitution and uniform logarithmic estimates for
Step 4 of the proof of Proposition 6.11. -/

noncomputable section

open Filter Finset
open scoped Topology

namespace KPZ.MeasurementExpansion

/-- The logarithmic change in inverse coupling for a length dilation. -/
@[expose] public def logShift (a : ℝ) : ℝ := Real.log a / (2 * Real.pi)

/-- Coefficients in the original units from the period-one series. -/
@[expose] public def velocityCoefficient (G : ℕ → ℝ) (L : ℝ) (m : ℕ) : ℝ :=
  (L ^ 2)⁻¹ * ∑ j ∈ Icc 1 m, ((m - 1).choose (j - 1) : ℝ) * logShift L ^ (m - j) * G j

public theorem velocityCoefficient_zero (G : ℕ → ℝ) (L : ℝ) :
    velocityCoefficient G L 0 = 0 := by simp [velocityCoefficient]

public theorem logShift_bound {a : ℝ} (ha : 1 ≤ a) :
    0 ≤ logShift a ∧ logShift a ≤ Real.log a := by
  have hn := Real.log_nonneg ha
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  exact ⟨div_nonneg hn (by positivity), div_le_self hn hp⟩

private theorem log_power (k : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (1 + logShift L) ^ k ≤ (k.factorial : ℝ) * Real.exp 1 * L := by
  obtain ⟨hb, hb'⟩ := logShift_bound hL
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc
    _ ≤ Real.exp (1 + logShift L) * (k.factorial : ℝ) :=
      (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (1 + logShift L) (add_nonneg zero_le_one hb) k)
    _ ≤ _ := by
      rw [Real.exp_add]
      have h := (Real.exp_le_exp.mpr hb').trans_eq (Real.exp_log (zero_lt_one.trans_le hL))
      calc
        _ ≤ Real.exp 1 * L * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) hf.le
        _ = _ := by ring

public theorem velocityCoefficient_bound (k : ℕ) {D L : ℝ} (hD : 0 ≤ D) (hL : 1 ≤ L)
    {G : ℕ → ℝ} (hG : ∀ j ≤ k, |G j| ≤ D) (m : ℕ) (hm : m ≤ k) :
    |velocityCoefficient G L m| ≤
      ((k : ℝ) * 2 ^ k * D * (k.factorial : ℝ) * Real.exp 1) * L⁻¹ := by
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hb, _⟩ := logShift_bound hL
  unfold velocityCoefficient
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (L ^ 2)⁻¹)]
  calc
    _ ≤ (L ^ 2)⁻¹ * ∑ j ∈ Icc 1 m, |((m-1).choose (j-1) : ℝ) * logShift L ^ (m-j) * G j| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (L ^ 2)⁻¹ * ((k : ℝ) * (2 ^ k * (1 + logShift L) ^ k * D)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ j ∈ Icc 1 m, 2 ^ k * (1 + logShift L) ^ k * D := by
          apply sum_le_sum
          intro j hj
          obtain ⟨_, hjm⟩ := mem_Icc.mp hj
          have hbin : ((m - 1).choose (j - 1) : ℝ) ≤ 2 ^ k := by
            exact_mod_cast (Nat.choose_le_two_pow (m-1) (j-1)).trans
              (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
          have hpow : logShift L ^ (m-j) ≤ (1 + logShift L) ^ k :=
            (pow_le_pow_left₀ hb (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hb _)]
          exact mul_le_mul (mul_le_mul hbin hpow (pow_nonneg hb _) (by positivity))
            (hG j (hjm.trans hm)) (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    _ ≤ (L ^ 2)⁻¹ * ((k : ℝ) * (2 ^ k * ((k.factorial : ℝ) * Real.exp 1 * L) * D)) := by
      gcongr
      exact log_power k hL
    _ = _ := by field_simp [hL₀.ne']

private theorem polynomial_remove_zero {k : ℕ} {u : ℝ} {a : ℕ → ℝ} (ha : a 0 = 0) :
    expansionPolynomial k u a = ∑ j ∈ Icc 1 k, u ^ j * a j := by
  unfold expansionPolynomial
  simp only [smul_eq_mul]
  rw [sum_range_succ', ha, mul_zero, add_zero, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range,
    show Order.succ k - 1 = k by change k + 1 - 1 = k; omega]
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm]

private theorem sum_binomial_change (k : ℕ) (u b : ℝ) (G : ℕ → ℝ) :
    (∑ j ∈ Icc 1 k, G j * ∑ m ∈ Icc j k, ((m-1).choose (j-1) : ℝ) * b ^ (m-j) * u ^ m) =
      ∑ m ∈ Icc 1 k, u ^ m * ∑ j ∈ Icc 1 m, ((m-1).choose (j-1) : ℝ) * b ^ (m-j) * G j := by
  classical
  have e₁ (j : ℕ) (hj : j ∈ Icc 1 k) : Icc j k = (Icc 1 k).filter (fun m => j ≤ m) := by
    ext m
    simp only [mem_Icc, mem_filter] at *
    omega
  have e₂ (m : ℕ) (hm : m ∈ Icc 1 k) : Icc 1 m = (Icc 1 k).filter (fun j => j ≤ m) := by
    ext j
    simp only [mem_Icc, mem_filter] at *
    omega
  calc
    _ = ∑ j ∈ Icc 1 k, ∑ m ∈ Icc 1 k,
        if j ≤ m then G j * (((m-1).choose (j-1) : ℝ) * b ^ (m-j) * u ^ m) else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [mul_sum, e₁ j hj, sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m hm
      rw [mul_sum, e₂ m hm, sum_filter]
      apply sum_congr rfl
      intro j _
      split_ifs
      · ring
      · rfl

public theorem velocityPolynomial_change (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D L u : ℝ} {G : ℕ → ℝ}, 0 ≤ D →
      1 ≤ L → 0 < u → u * logShift L ≤ 1/2 → G 0 = 0 → (∀ j ≤ k, |G j| ≤ D) →
      |(L ^ 2)⁻¹ * expansionPolynomial k (u / (1 - u * logShift L)) G -
          expansionPolynomial k u (velocityCoefficient G L)| ≤ C * D * u ^ (k+1) := by
  obtain ⟨C, hC, h⟩ := Foundations.rescaledCouplingPowerTaylor k
  let E := (k.factorial : ℝ) * Real.exp 1
  have hE : 0 < E := mul_pos (by exact_mod_cast Nat.factorial_pos k) (Real.exp_pos _)
  refine ⟨1 + (k : ℝ) * C * E, by positivity, ?_⟩
  intro D L u G hD hL hu hub hG₀ hG
  let b := logShift L
  let K := Icc 1 k
  have hL₀ := zero_lt_one.trans_le hL
  have hb : 0 ≤ b := (logShift_bound hL).1
  let V (j : ℕ) := ∑ m ∈ Icc j k, ((m-1).choose (j-1) : ℝ) * b ^ (m-j) * u ^ m
  rw [polynomial_remove_zero hG₀, polynomial_remove_zero (velocityCoefficient_zero G L)]
  have he : (∑ m ∈ K, u ^ m * velocityCoefficient G L m) =
      (L ^ 2)⁻¹ * ∑ j ∈ K, G j * V j := by
    rw [sum_binomial_change, mul_sum]
    apply sum_congr rfl
    intro m _
    unfold velocityCoefficient b
    ring
  change |(L ^ 2)⁻¹ * (∑ j ∈ K, (u / (1 - u * b)) ^ j * G j) -
    (∑ m ∈ K, u ^ m * velocityCoefficient G L m)| ≤ _
  rw [he, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (L ^ 2)⁻¹)]
  have hsum : (∑ j ∈ K, |(u / (1 - u * b)) ^ j * G j - G j * V j|) ≤
      (k : ℝ) * (C * (1+b)^k * u^(k+1) * D) := by
    calc
      _ ≤ ∑ j ∈ K, C * (1+b)^k * u^(k+1) * D := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
        rw [show (u / (1 - u*b)) ^ j * G j - G j * V j =
          ((u / (1-u*b)) ^ j - V j) * G j by ring, abs_mul]
        exact mul_le_mul (h j hj₁ hj₂ u b hu hb hub) (hG j hj₂) (abs_nonneg _) (by positivity)
      _ = _ := by simp [K]
  calc
    _ ≤ (L ^ 2)⁻¹ * ((k : ℝ) * (C * (1+b)^k * u^(k+1) * D)) :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hsum) (by positivity)
    _ ≤ (L ^ 2)⁻¹ * ((k : ℝ) * (C * (E * L) * u^(k+1) * D)) := by
      gcongr
      exact log_power k hL
    _ = ((k : ℝ) * C * E) * D * u^(k+1) * L⁻¹ := by field_simp [hL₀.ne']
    _ ≤ _ := by
      have hinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
      exact (mul_le_of_le_one_right (by positivity) hinv).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left zero_le_one) hD) (pow_nonneg hu.le _))

public theorem weak_log_window (k : ℕ) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧ ∀ u ∈ Set.Ioc (0 : ℝ) U,
      u * Real.log ((u ^ (k+1))⁻¹) ≤ 1 := by
  have ht : Tendsto (fun u : ℝ => -((k : ℝ) + 1) * (Real.log u * u)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, mul_zero] using
      (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos).const_mul (-((k : ℝ) + 1))
  have he := ht (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨U, hU, hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨min U 1, lt_min hU one_pos, min_le_right _ _, ?_⟩
  intro u hu
  have hp : -((k : ℝ) + 1) * (Real.log u * u) < 1 := hI ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  rw [Real.log_inv, Real.log_pow, Nat.cast_add, Nat.cast_one]
  linarith only [hp, show u * -( ((k : ℝ) + 1) * Real.log u) =
    -((k : ℝ) + 1) * (Real.log u * u) by ring]

end KPZ.MeasurementExpansion
