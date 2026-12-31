module

public import KPZ.Statements.Foundations.WeakCoordinate
public import KPZ.Statements.Sec05.Interval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Real.Pi.Bounds

/-! The two scalar products in the last step of Lemma 6.7. Concatenating the lists allows one
Taylor remainder estimate at their total insertion count. -/

namespace KPZ.Futures

open Finset

private def appendCutoffs (D E : ℕ → ℝ) (q : ℕ) (h : ℕ) : ℝ :=
  if h < q then D h else E (h - q)

private theorem prod_appendCutoffs {R : Type*} [CommMonoid R] (F : ℝ → R)
    (D E : ℕ → ℝ) (q r : ℕ) :
    (∏ h ∈ range (q + r), F (appendCutoffs D E q h)) =
      (∏ h ∈ range q, F (D h)) * ∏ h ∈ range r, F (E h) := by
  rw [prod_range_add]
  congr 1
  · apply prod_congr rfl
    intro h hh
    simp only [appendCutoffs, ite_eq_left (mem_range.mp hh)]
  · apply prod_congr rfl
    intro h _
    simp only [appendCutoffs, ite_eq_right (show ¬ q + h < q by omega), Nat.add_sub_cancel_left]

private noncomputable def annularPolynomial (D : ℕ → ℝ) (q a : ℕ) : Polynomial ℝ :=
  ∏ h ∈ range q, ∑ j ∈ Icc 1 a,
    Polynomial.monomial j ((Real.log (D h * 1) / (2 * Real.pi)) ^ (j-1))

private theorem annularFactor_coeff (x : ℝ) (a j : ℕ) (hj : j ≤ a) :
    (∑ k ∈ Icc 1 a, Polynomial.monomial k (x ^ (k-1))).coeff j =
      if 1 ≤ j then x ^ (j-1) else 0 := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', mem_Icc, hj, and_true]

private theorem annularPolynomial_coeff_congr (D : ℕ → ℝ) (q a b j : ℕ)
    (ha : j ≤ a) (hb : j ≤ b) :
    (annularPolynomial D q a).coeff j = (annularPolynomial D q b).coeff j := by
  induction q generalizing j with
  | zero => simp [annularPolynomial]
  | succ q ih =>
    simp only [annularPolynomial, prod_range_succ, Polynomial.coeff_mul]
    apply sum_congr rfl
    intro p hp
    have hsum : p.1 + p.2 = j := by simpa using hp
    have hfirst := ih p.1 (by omega) (by omega)
    rw [annularFactor_coeff _ _ _ (by omega), annularFactor_coeff _ _ _ (by omega)]
    exact congrArg (· * _) hfirst

private theorem annularPolynomial_coeff (D : ℕ → ℝ) (q a j : ℕ) (hj : j ≤ a) :
    (annularPolynomial D q a).coeff j = annularTrialCoefficient 1 D q j :=
  annularPolynomial_coeff_congr D q a j j hj le_rfl

private theorem annular_appendCutoffs (D E : ℕ → ℝ) (q r a : ℕ) :
    annularTrialCoefficient 1 (appendCutoffs D E q) (q+r) a =
      ∑ j ∈ range (a+1), annularTrialCoefficient 1 D q j *
        annularTrialCoefficient 1 E r (a-j) := by
  change (annularPolynomial (appendCutoffs D E q) (q+r) a).coeff a = _
  rw [show annularPolynomial (appendCutoffs D E q) (q+r) a =
      annularPolynomial D q a * annularPolynomial E r a by
    unfold annularPolynomial
    exact prod_appendCutoffs (fun x => ∑ j ∈ Icc 1 a,
      Polynomial.monomial j ((Real.log (x * 1) / (2 * Real.pi)) ^ (j-1))) D E q r, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j hj
  rw [annularPolynomial_coeff _ _ _ _ (by have := mem_range.mp hj; omega),
    annularPolynomial_coeff _ _ _ _ (Nat.sub_le _ _)]

private theorem cutoff_slope_bounds {K N : ℕ} {d A : ℝ} (hd : 0 < d)
    (hN : 1 ≤ N) (α : ℕ → ℝ) (hα : ∀ h < K, 0 ≤ α h ∧ α h ≤ A) :
    let D h := trialCutoff α N h
    (∀ h < K, |Real.log (D h * 1) / (2 * Real.pi)| ≤ (A + 1) * N) ∧
    (∀ h < K, D h < 2 * d → Real.log (1 / d) / (2 * Real.pi) ≤ (A + 1) * N) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hl₂ : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  constructor
  · intro h hh
    have hαN := mul_nonneg (hα h hh).1 (Nat.cast_nonneg N)
    change |Real.log (trialCutoff α N h * 1) / (2 * Real.pi)| ≤ _
    rw [trialCutoff, mul_one, Real.log_exp, abs_div, abs_of_nonneg (zero_le_one.trans hpi),
      abs_neg, abs_of_nonneg hαN]
    calc
      _ ≤ α h * N := div_le_self hαN hpi
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [(hα h hh).2]) (Nat.cast_nonneg N)
  · intro h hh hlt
    have ha := mul_le_mul_of_nonneg_right (hα h hh).2 (Nat.cast_nonneg (α := ℝ) N)
    have hlog := Real.strictMonoOn_log (Set.mem_Ioi.mpr (Real.exp_pos (-(α h * N))))
      (Set.mem_Ioi.mpr (by positivity : 0 < 2 * d))
      (show Real.exp (-(α h * N)) < 2 * d from hlt)
    rw [Real.log_exp, Real.log_mul (by norm_num) hd.ne'] at hlog
    have hbound : Real.log (1 / d) ≤ (A + 1) * N := by
      rw [one_div, Real.log_inv, add_mul, one_mul]
      linarith
    have hpos : 0 ≤ (A + 1) * (N : ℝ) :=
      mul_nonneg (by linarith [(hα h hh).1, (hα h hh).2]) (Nat.cast_nonneg N)
    exact (div_le_div_of_nonneg_right hbound (zero_le_one.trans hpi)).trans
      (div_le_self hpos hpi)

/-- Taylor coefficients for the product of the two future strength factors. -/
public theorem twoFutureCoefficients (hTaylor : Foundations.TrialStrengthProductTaylor.Stmt)
    (η : Mollifier) (K : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ c u₀ C : ℝ, 0 < c ∧ 0 < u₀ ∧ 0 < C ∧
    ∀ (d : ℝ), 0 < d → d ≤ 1 → ∀ N : ℕ, 1 ≤ N →
    ∀ α₁ α₂ : ℕ → ℝ,
      (∀ h < K, 0 ≤ α₁ h ∧ α₁ h ≤ A) →
      (∀ h < K, 0 ≤ α₂ h ∧ α₂ h ≤ A) →
      let D₁ := trialCutoff α₁ N
      let D₂ := trialCutoff α₂ N
      ∃ b : ℕ → ℕ → ℕ → ℝ,
        (∀ q₁ q₂ a, a ≤ K → q₁ + q₂ ≤ K →
          |b q₁ q₂ a| ≤ C * (1 + (N : ℝ)) ^ (K + 1) ∧
          (a < q₁ + q₂ → b q₁ q₂ a = 0) ∧
          ((∀ h < q₁, 2 * d ≤ D₁ h) → (∀ h < q₂, 2 * d ≤ D₂ h) →
            b q₁ q₂ a = ∑ j ∈ range (a+1),
              annularTrialCoefficient 1 D₁ q₁ j * annularTrialCoefficient 1 D₂ q₂ (a-j))) ∧
        (∀ v, WeakCoupling η u₀ d v → referenceCoupling η d v * (1 + (N : ℝ)) ≤ c →
          ∀ q₁ q₂, q₁ + q₂ ≤ K →
            |(∏ h ∈ range q₁, trialStrength η d v (D₁ h)) *
              (∏ h ∈ range q₂, trialStrength η d v (D₂ h)) -
              ∑ a ∈ range (K+1), referenceCoupling η d v ^ a * b q₁ q₂ a| ≤
              C * (1 + (N : ℝ)) ^ (K + 1) * referenceCoupling η d v ^ (K+1)) := by
  classical
  obtain ⟨c, u₀, C, hc, hu₀, hC, hTaylor⟩ := hTaylor η K
  let L := A + 1
  have hL : 1 ≤ L := by dsimp [L]; linarith
  refine ⟨c / L, u₀, C * L ^ (K+1), div_pos hc (zero_lt_one.trans_le hL), hu₀,
    mul_pos hC (pow_pos (zero_lt_one.trans_le hL) _), ?_⟩
  intro d hd hd₁ N hN α₁ α₂ hα₁ hα₂
  let D₁ := trialCutoff α₁ N
  let D₂ := trialCutoff α₂ N
  let B := L * (N : ℝ)
  have hB : 0 ≤ B := mul_nonneg (zero_le_one.trans hL) (Nat.cast_nonneg _)
  have hs : 1 + B ≤ L * (1 + (N : ℝ)) := by rw [mul_add, mul_one]; linarith
  have hs₁ : 1 ≤ 1 + B := by linarith
  obtain ⟨hlog₁, hbare₁⟩ := cutoff_slope_bounds hd hN α₁ hα₁
  obtain ⟨hlog₂, hbare₂⟩ := cutoff_slope_bounds hd hN α₂ hα₂
  have ht (q r : ℕ) (hqr : q + r ≤ K) :
      ∃ b' : ℕ → ℝ,
        (∀ a ≤ K, |b' a| ≤ C * L ^ (K+1) * (1 + (N : ℝ)) ^ (K+1) ∧
          (a < q+r → b' a = 0) ∧
          ((∀ h < q, 2*d ≤ D₁ h) → (∀ h < r, 2*d ≤ D₂ h) →
            b' a = ∑ j ∈ range (a+1),
              annularTrialCoefficient 1 D₁ q j * annularTrialCoefficient 1 D₂ r (a-j))) ∧
        (∀ v, WeakCoupling η u₀ d v → referenceCoupling η d v * (1 + (N : ℝ)) ≤ c/L →
          |(∏ h ∈ range q, trialStrength η d v (D₁ h)) *
              (∏ h ∈ range r, trialStrength η d v (D₂ h)) -
              ∑ a ∈ range (K+1), referenceCoupling η d v ^ a * b' a| ≤
            C * L ^ (K+1) * (1 + (N : ℝ)) ^ (K+1) * referenceCoupling η d v ^ (K+1)) := by
    let D : ℕ → ℝ := fun h =>
      if h < q + r then appendCutoffs D₁ D₂ q h else 1
    have hpos (h : ℕ) (hh : h < K) : 0 < D h := by
      dsimp only [D, appendCutoffs, D₁, D₂, trialCutoff]
      split_ifs <;> positivity
    have hlog (h : ℕ) (hh : h < K) (_ : 2 * (d / 1) ≤ D h) :
        |Real.log (D h * 1) / (2 * Real.pi)| ≤ B := by
      dsimp only [D, appendCutoffs]
      split_ifs with hp hq
      · exact hlog₁ h hh
      · exact hlog₂ (h-q) (by omega)
      · simpa only [one_mul, Real.log_one, zero_div, abs_zero] using hB
    have hbare (h : ℕ) (hh : h < K) (hb : D h < 2 * (d / 1)) :
        Real.log (1 / d) / (2 * Real.pi) ≤ B := by
      rw [div_one] at hb
      by_cases hp : h < q + r
      · simp only [D, appendCutoffs, ite_eq_left hp] at hb
        split_ifs at hb with hq
        · exact hbare₁ h hh hb
        · exact hbare₂ (h-q) (by omega) hb
      · rw [show D h = 1 from ite_eq_right hp] at hb
        have hle : Real.log (1 / d) ≤ 1 := by
          have hd' : 1 / d ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
          exact (Real.log_le_sub_one_of_pos (one_div_pos.mpr hd)).trans (by linarith)
        have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
        calc
          _ ≤ 1 / (2 * Real.pi) := div_le_div_of_nonneg_right hle (by positivity)
          _ ≤ 1 := div_le_self zero_le_one hpi
          _ ≤ B := one_le_mul_of_one_le_of_one_le hL hn
    obtain ⟨b, hb, hv⟩ := hTaylor d 1 B D hd hd₁ zero_lt_one hB hpos hlog hbare
    have hD (h : ℕ) (hh : h ∈ range (q+r)) : D h = appendCutoffs D₁ D₂ q h :=
      ite_eq_left (mem_range.mp hh)
    have hp : ∀ (F : ℝ → ℝ), (∏ h ∈ range (q+r), F (D h)) =
        (∏ h ∈ range q, F (D₁ h)) * ∏ h ∈ range r, F (D₂ h) := fun F =>
      (prod_congr rfl fun h hh => congrArg F (hD h hh)).trans (prod_appendCutoffs F D₁ D₂ q r)
    refine       ⟨b (q+r), ?_, ?_⟩
    · intro a ha
      obtain ⟨hb₁, hb₂, hb₃⟩ := hb (q+r) a hqr ha
      have hpow : (1+B)^a ≤ (L * (1+(N:ℝ)))^(K+1) :=
        (pow_le_pow_right₀ hs₁ (show a ≤ K+1 by omega)).trans
          (pow_le_pow_left₀ (zero_le_one.trans hs₁) hs _)
      refine ⟨hb₁.trans ?_, hb₂, fun h₁ h₂ => ?_⟩
      · rw [mul_assoc C, ← mul_pow]
        exact mul_le_mul_of_nonneg_left hpow hC.le
      · rw [hb₃ (fun h hh => ?_)]
        · have he : annularTrialCoefficient 1 D (q+r) a =
              annularTrialCoefficient 1 (appendCutoffs D₁ D₂ q) (q+r) a := by
            unfold annularTrialCoefficient
            apply congrArg (fun p : Polynomial ℝ => p.coeff a)
            apply prod_congr rfl
            intro h hh
            rw [hD h hh]
          rw [he, annular_appendCutoffs]
        · rw [div_one, hD h (mem_range.mpr hh), appendCutoffs]
          split_ifs with hq
          · exact h₁ h hq
          · exact h₂ (h-q) (by omega)
    · intro v hw hwin
      let u := referenceCoupling η d v
      have hu := hw.coupling_pos
      have hw' : u * (1+B) ≤ c := by
        calc
          _ ≤ u * (L * (1+(N:ℝ))) := mul_le_mul_of_nonneg_left hs hu.le
          _ = (u * (1+(N:ℝ))) * L := by ring
          _ ≤ c := (le_div_iff₀ (zero_lt_one.trans_le hL)).mp hwin
      have hb' := hv v hw hw' (q+r) K hqr le_rfl
      rw [div_one, hp] at hb'
      refine hb'.trans ?_
      rw [mul_assoc C (L ^ (K+1)), ← mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hs₁) hs _) hC.le) (pow_nonneg hu.le _)
  let b (q r : ℕ) : ℕ → ℝ := if h : q+r ≤ K then (ht q r h).choose else 0
  refine ⟨b, fun q r a ha hqr => ?_, fun v hw hwin q r hqr => ?_⟩
  · simpa only [b, dite_eq_left hqr] using (ht q r hqr).choose_spec.1 a ha
  · simpa only [b, dite_eq_left hqr] using (ht q r hqr).choose_spec.2 v hw hwin

end KPZ.Futures
