module

public import KPZ.Defs.TrialOperators
public import KPZ.Proofs.Sec06.Expansion.Polynomial
import KPZ.Proofs.Sec06.Expansion.Variation

/-! Propagation of one-step errors through the finite polynomial, Step 2 of the proof of Theorem
6.4. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

private theorem next_power_bound {x D : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D) (J : ℕ) :
    x ^ (J + 1) + D * x ^ J ≤ (x + D) ^ (J + 1) := by
  rw [pow_succ' x, ← add_mul, pow_succ' (x + D)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (le_add_of_nonneg_right hD) J)
    (add_nonneg hx hD)

private theorem variation_smul_le {n : ℕ} (ν : PositionMeasures n) {c R : ℝ}
    (hc : 0 ≤ c) (hν : weightedVariation 1 ν ≤ ENNReal.ofReal R) :
    weightedVariation 1 (c • ν) ≤ ENNReal.ofReal (c * R) := by
  rw [weightedVariation_smul, abs_of_nonneg hc, ENNReal.ofReal_mul hc]
  exact mul_le_mul' le_rfl hν

/-- Uniform local remainders with a polynomial loss accumulate only a
polynomial loss. The degree-zero term uses the unit contraction bound. -/
public theorem interval_substitution
    {l : ℝ≥0∞} {N n K : ℕ}
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (A : ℕ → (m : ℕ) → PositionMeasures m)
    (hA : ∀ i m, IsProjectedMeasure l (A i m))
    {M u e : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) (hu₁ : u ≤ 1) (he : 0 ≤ e)
    (hF : ∀ i m a, i < N → m + 2 * a ≤ n → a ≤ K →
      ∀ ν : PositionMeasures (m + 2 * a), IsProjectedMeasure l ν →
        IsProjectedMeasure l (F i m a ν) ∧
        weightedVariation 1 (F i m a ν) ≤
          ENNReal.ofReal (if a = 0 then 1 else M) * weightedVariation 1 ν)
    (hstep : ∀ i m J, i < N → m + 2 * J ≤ n → J ≤ K →
      weightedVariation 1 (A i m -
        ∑ a ∈ Finset.range (J + 1), u ^ a • F i m a (A (i + 1) (m + 2 * a))) ≤
        ENNReal.ofReal (M * (u ^ (J + 1) + e))) :
    ∀ i L m J, i + L = N → m + 2 * J ≤ n → J ≤ K →
      let P := expansionPolynomial J u (intervalCoefficient F (A N) i L m)
      IsProjectedMeasure l P ∧ weightedVariation 1 (A i m - P) ≤
        ENNReal.ofReal ((1 + L * (1 + K * M)) ^ (J + 1) * M * (u ^ (J + 1) + e)) := by
  let D : ℝ := 1 + K * M
  have hD : 0 ≤ D := by positivity
  intro i L
  induction L generalizing i with
  | zero =>
    intro m J hi _ _
    have hi' : i = N := by omega
    subst i
    dsimp only
    rw [expansionPolynomial_interval_nil, sub_self, weightedVariation_zero]
    exact ⟨hA _ _, bot_le⟩
  | succ L ih =>
    intro m J hi hm hJ
    dsimp only
    rw [expansionPolynomial_interval_succ]
    have hi' : i < N := by omega
    let P (a : ℕ) :=
      expansionPolynomial (J - a) u (intervalCoefficient F (A N) (i + 1) L (m + 2 * a))
    let S := Finset.range (J + 1)
    let E : ℝ := M * (u ^ (J + 1) + e)
    let x : ℝ := 1 + L * D
    have hE : 0 ≤ E := by positivity
    have hx : 1 ≤ x := le_add_of_nonneg_right (by positivity)
    have hrec (a : ℕ) (ha : a ∈ S) :
        IsProjectedMeasure l (P a) ∧ weightedVariation 1 (A (i + 1) (m + 2 * a) - P a) ≤
          ENNReal.ofReal (x ^ (J - a + 1) * M * (u ^ (J - a + 1) + e)) := by
      have ha' : a ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      exact ih (i + 1) (m + 2 * a) (J - a) (by omega) (by omega) (by omega)
    have hproj (a : ℕ) (ha : a ∈ S) (ν : PositionMeasures (m + 2 * a))
        (hν : IsProjectedMeasure l ν) := by
      have ha' : a ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      exact hF i m a hi' (by omega) (by omega) ν hν
    refine ⟨projected_sum S _ (fun a ha => projected_smul (hproj a ha _ (hrec a ha).1).1 _), ?_⟩
    let R := A i m - ∑ a ∈ S, u ^ a • F i m a (A (i + 1) (m + 2 * a))
    let err (a : ℕ) := u ^ a • F i m a (A (i + 1) (m + 2 * a) - P a)
    have hR : A i m - (∑ a ∈ S, u ^ a • F i m a (P a)) = R + ∑ a ∈ S, err a := by
      simp only [R, err, map_sub, smul_sub, Finset.sum_sub_distrib]
      abel
    have herr (a : ℕ) (ha : a ∈ S) :
        weightedVariation 1 (err a) ≤
          ENNReal.ofReal ((if a = 0 then 1 else M) * x ^ (J - a + 1) * E) := by
      let c : ℝ := if a = 0 then 1 else M
      have hc : 0 ≤ c := by dsimp [c]; split <;> positivity
      have hp := (hproj a ha (A (i + 1) (m + 2 * a) - P a)
        (projected_sub (hA (i + 1) (m + 2 * a)) (hrec a ha).1)).2
      have hp' : weightedVariation 1 (F i m a (A (i + 1) (m + 2 * a) - P a)) ≤
          ENNReal.ofReal (c * (x ^ (J - a + 1) * M * (u ^ (J - a + 1) + e))) := by
        rw [ENNReal.ofReal_mul hc]
        exact hp.trans (mul_le_mul' le_rfl (hrec a ha).2)
      apply (variation_smul_le _ (pow_nonneg hu a) hp').trans
      apply ENNReal.ofReal_le_ofReal
      have ha' : a ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      calc
        _ = (c * x ^ (J - a + 1) * M) * (u ^ (J + 1) + u ^ a * e) := by
          have heq : u ^ a * u ^ (J - a + 1) = u ^ (J + 1) := by
            rw [← pow_add, show a + (J - a + 1) = J + 1 by omega]
          linear_combination (c * x ^ (J - a + 1) * M) * heq
        _ ≤ _ := by
          dsimp only [E, c]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_of_le_one_left he (pow_le_one₀ hu hu₁)) _) (by positivity)
    have hb (a : ℕ) (ha : a ∈ S) (ha₀ : a ≠ 0) :
        weightedVariation 1 (err a) ≤ ENNReal.ofReal (M * x ^ J * E) := by
      have ha' : a ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      refine (herr a ha).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [ite_eq_right ha₀]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (by omega)) hM) hE
    have hsum : (∑ a ∈ S, weightedVariation 1 (err a)) ≤
        ENNReal.ofReal (x ^ (J + 1) * E + J * (M * x ^ J * E)) := by
      dsimp only [S]
      rw [Finset.sum_range_succ']
      have hzero := herr 0 (Finset.mem_range.mpr (Nat.zero_lt_succ J))
      simp only [ite_true, one_mul, Nat.sub_zero] at hzero
      have hsucc : (∑ a ∈ Finset.range J, weightedVariation 1 (err (a + 1))) ≤
          ∑ _ ∈ Finset.range J, ENNReal.ofReal (M * x ^ J * E) :=
        Finset.sum_le_sum fun a ha => hb _ (Finset.mem_range.mpr (by
          have := Finset.mem_range.mp ha
          omega)) (Nat.succ_ne_zero a)
      refine (add_le_add hsucc hzero).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg J), add_comm,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    change weightedVariation 1 (A i m - ∑ a ∈ S, u ^ a • F i m a (P a)) ≤ _
    rw [hR]
    refine (weightedVariation_add 1 _ _).trans ((add_le_add (hstep i m J hi' hm hJ)
      ((weightedVariation_sum 1 S err).trans hsum)).trans ?_)
    rw [← ENNReal.ofReal_add hE (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hxJ : 1 ≤ x ^ J := one_le_pow₀ hx
    have hJK : (J : ℝ) ≤ K := by exact_mod_cast hJ
    have hdom : 1 + (J : ℝ) * (M * x ^ J) ≤ D * x ^ J := by
      dsimp only [D]
      calc
        _ ≤ x ^ J + (K : ℝ) * (M * x ^ J) :=
          add_le_add hxJ (mul_le_mul_of_nonneg_right hJK (by positivity))
        _ = _ := by ring
    calc
      _ = (x ^ (J + 1) + (1 + (J : ℝ) * (M * x ^ J))) * E := by ring
      _ ≤ (x ^ (J + 1) + D * x ^ J) * E :=
        mul_le_mul_of_nonneg_right (add_le_add_right hdom _) hE
      _ ≤ (x + D) ^ (J + 1) * E :=
        mul_le_mul_of_nonneg_right (next_power_bound (zero_le_one.trans hx) hD J) hE
      _ = _ := by
        rw [show (x + D) = 1 + ((L + 1 : ℕ) : ℝ) * D by
          dsimp [x]; push_cast; ring]
        dsimp only [D,E]
        ring

end KPZ.Expansion
