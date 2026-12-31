module

public import KPZ.Defs.TrialOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The finite sums in the annular comparison pay the profile bounds only
at insertion degrees, Step 4 of the proof of Theorem 6.4. -/

open MeasureTheory

namespace KPZ.Expansion

public theorem annularTrialCoefficient_zero_zero (a : ℝ) (D : ℕ → ℝ) :
    annularTrialCoefficient a D 0 0 = 1 := by
  simp only [annularTrialCoefficient,Finset.range_zero,Finset.prod_empty,Polynomial.coeff_one_zero]

private theorem comparisonWeight_le {U H : ℝ} (hU : 1 ≤ U) (hH : 1 ≤ H)
    {w : ℝ} {a q : ℕ} (hq : q ≤ a) (hw : |w| ≤ U) (hw₀ : a = 0 → |w| ≤ 1) :
    |w| * H^q ≤ (U*H)^a := by
  by_cases ha : a = 0
  · have hq₀ : q = 0 := by omega
    simpa only [ha,hq₀,pow_zero,mul_one] using hw₀ ha
  have ha₁ : 1 ≤ a := Nat.pos_of_ne_zero ha
  rw [mul_pow]
  exact mul_le_mul (hw.trans (by simpa only [pow_one] using pow_le_pow_right₀ hU ha₁))
    (pow_le_pow_right₀ hH hq) (by positivity) (by positivity)

public theorem intervalComparison_budget {K a : ℕ} (ha : a ≤ K) {U H C : ℝ}
    (hU : 1 ≤ U) (hH : 1 ≤ H) (hC : 0 ≤ C) (w : Fin (a+1) → ℝ)
    (hw : ∀ q, |w q| ≤ U) (hw₀ : ∀ q, a = 0 → |w q| ≤ 1) :
    ∑ q, |w q| * (C*H^q.val) ≤ ((K:ℝ)+1)*C*(U*H)^a := by
  have he (q : Fin (a+1)) :
      |w q| * (C*H^q.val) ≤ C*(U*H)^a := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (comparisonWeight_le hU hH (Nat.le_of_lt_succ q.isLt) (hw q) (hw₀ q)) hC
  refine (Finset.sum_le_sum (fun q _ => he q)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)

public theorem outputComparison_budget {K a n r₁ r₂ : ℕ} (ha : a ≤ K) (hr₁ : r₁ ≤ n) (hr₂ : r₂ ≤ n)
    {U H C : ℝ} (hU : 1 ≤ U) (hH : 1 ≤ H) (b : ℕ → ℕ → ℝ)
    (hb : ∀ q₁ q₂, q₁+q₂ ≤ a → |b q₁ q₂| ≤ U)
    (hb₀ : ∀ q₁ q₂, q₁+q₂ ≤ a → a = 0 → |b q₁ q₂| ≤ 1) :
    ∑ q ∈ (Finset.range (a+1) ×ˢ Finset.range (a+1)).filter (fun q => q.1+q.2 ≤ a),
      |(r₁.factorial : ℝ)*r₂.factorial*b q.1 q.2| * ((C*H^q.1)*(C*H^q.2)) ≤
      ((K:ℝ)+1)^2 * (n.factorial:ℝ)^2 * C^2 * (U*H)^a := by
  let S := (Finset.range (a+1) ×ˢ Finset.range (a+1)).filter (fun q => q.1+q.2 ≤ a)
  have he (q : ℕ × ℕ) (hq : q ∈ S) :
      |(r₁.factorial : ℝ)*r₂.factorial*b q.1 q.2| * ((C*H^q.1)*(C*H^q.2)) ≤
        (n.factorial:ℝ)^2 * C^2 * (U*H)^a := by
    have hqa := (Finset.mem_filter.mp hq).2
    have hF₁ : (r₁.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hr₁
    have hF₂ : (r₂.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hr₂
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r₁.factorial:ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (r₂.factorial:ℝ))]
    calc
      _ = ((r₁.factorial:ℝ)*r₂.factorial)*C^2 * (|b q.1 q.2| * H^(q.1+q.2)) := by
        rw [pow_add]
        ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_right ((mul_le_mul hF₁ hF₂ (by positivity) (by positivity)).trans_eq
          (by ring)) (by positivity))
        (comparisonWeight_le hU hH hqa (hb _ _ hqa) (hb₀ _ _ hqa)) (by positivity) (by positivity)
  have hcard : (S.card : ℝ) ≤ ((K:ℝ)+1)^2 := by
    have hh := Finset.card_filter_le (s := Finset.range (a+1) ×ˢ Finset.range (a+1))
      (fun q : ℕ × ℕ => q.1+q.2 ≤ a)
    rw [Finset.card_product,Finset.card_range] at hh
    have h' : (S.card : ℝ) ≤ ((a:ℝ)+1)^2 := by
      exact_mod_cast hh.trans_eq (by ring : (a+1)*(a+1) = (a+1)^2)
    exact h'.trans (pow_le_pow_left₀ (by positivity) (by gcongr) 2)
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

end KPZ.Expansion
