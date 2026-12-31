module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Collecting the scalar coefficients by total insertion count in
the proof of Lemma 6.7. Products whose total insertion count exceeds the
truncation order enter the remainder. -/

open Finset

namespace KPZ.Futures

private theorem sum_supported {K a : ℕ} (ha : a ≤ K) (f : ℕ → ℕ → ℝ)
    (hf : ∀ q r, a < q+r → f q r = 0) :
    (∑ q ∈ range (K+1), ∑ r ∈ range (K+1), f q r) =
      ∑ q ∈ range (a+1), ∑ r ∈ range (a+1), f q r := by
  have hsub : range (a+1) ⊆ range (K+1) := range_mono (by omega)
  calc
    _ = ∑ q ∈ range (a+1), ∑ r ∈ range (K+1), f q r := by
      symm
      apply sum_subset hsub
      intro q _ hq
      apply sum_eq_zero
      intro r _
      apply hf
      rw [mem_range] at hq
      omega
    _ = _ := by
      apply sum_congr rfl
      intro q _
      symm
      apply sum_subset hsub
      intro r _ hr
      apply hf
      rw [mem_range] at hr
      omega

/-- Scalar Taylor remainder after summing the averaged normalized rows. -/
public theorem collect_futureScalars (K : ℕ) {u E M : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (hE : 1 ≤ E) (γ₁ γ₂ : ℕ → ℝ) (b : ℕ → ℕ → ℕ → ℝ)
    (I : ℕ → ℕ → ℝ) (hI : ∀ q ≤ K, ∀ r ≤ K, |I q r| ≤ M)
    (hγ₁ : ∀ j < K, 0 ≤ γ₁ j ∧ γ₁ j ≤ u) (hγ₂ : ∀ j < K, 0 ≤ γ₂ j ∧ γ₂ j ≤ u)
    (hb : ∀ q r a, a ≤ K → a < q+r → b q r a = 0)
    (herr : ∀ q r, q+r ≤ K →
      |(∏ j ∈ range q, γ₁ j) * (∏ j ∈ range r, γ₂ j) -
        ∑ a ∈ range (K+1), u^a * b q r a| ≤ E * u^(K+1)) :
    |(∑ q ∈ range (K+1), ∑ r ∈ range (K+1),
        ((∏ j ∈ range q, γ₁ j) * (∏ j ∈ range r, γ₂ j)) * I q r) -
        ∑ a ∈ range (K+1), u^a * ∑ q ∈ range (a+1), ∑ r ∈ range (a+1),
          if q+r ≤ a then b q r a * I q r else 0| ≤
      ((K:ℝ)+1)^2 * E * M * u^(K+1) := by
  classical
  let S := range (K+1)
  let G (q r : ℕ) := (∏ j ∈ range q, γ₁ j) * (∏ j ∈ range r, γ₂ j)
  let W (q r : ℕ) := ∑ a ∈ S, u^a * b q r a
  have he (q r : ℕ) (hq : q ∈ S) (hr : r ∈ S) :
      |G q r - W q r| ≤ E * u^(K+1) := by
    have hq' := mem_range.mp hq
    have hr' := mem_range.mp hr
    by_cases h : q+r ≤ K
    · exact herr _ _ h
    · have hW : W q r = 0 := sum_eq_zero fun a ha => by
        have ha' := mem_range.mp ha
        rw [hb q r a (by omega) (by omega), mul_zero]
      have hprod (γ : ℕ → ℝ) (hg : ∀ j < K, 0 ≤ γ j ∧ γ j ≤ u)
          (t : ℕ) (ht : t ≤ K) : 0 ≤ ∏ j ∈ range t, γ j ∧ ∏ j ∈ range t, γ j ≤ u^t := by
        have hj (j : ℕ) (hj : j ∈ range t) : j < K := (mem_range.mp hj).trans_le ht
        refine ⟨prod_nonneg fun j hj' => (hg j (hj j hj')).1, ?_⟩
        calc
          _ ≤ ∏ _ ∈ range t, u :=
            prod_le_prod₀ (fun j hj' => (hg j (hj j hj')).1) fun j hj' => (hg j (hj j hj')).2
          _ = _ := by rw [prod_const, card_range]
      obtain ⟨h₁,h₁'⟩ := hprod γ₁ hγ₁ q (by omega)
      obtain ⟨h₂,h₂'⟩ := hprod γ₂ hγ₂ r (by omega)
      rw [hW, sub_zero, abs_of_nonneg (mul_nonneg h₁ h₂)]
      calc
        _ ≤ u^q * u^r := mul_le_mul h₁' h₂' h₂ (pow_nonneg hu _)
        _ = u^(q+r) := (pow_add _ _ _).symm
        _ ≤ u^(K+1) := pow_le_pow_of_le_one hu hu₁ (by omega)
        _ ≤ E * u^(K+1) := le_mul_of_one_le_left (pow_nonneg hu _) hE
  have hrewrite :
      (∑ a ∈ S, u^a * ∑ q ∈ range (a+1), ∑ r ∈ range (a+1),
          if q+r ≤ a then b q r a * I q r else 0) =
        ∑ q ∈ S, ∑ r ∈ S, W q r * I q r := by
    have hpol (a : ℕ) (ha : a ∈ S) :
        (∑ q ∈ range (a+1), ∑ r ∈ range (a+1), if q+r ≤ a then b q r a * I q r else 0) =
          ∑ q ∈ S, ∑ r ∈ S, b q r a * I q r := by
      have ha' : a ≤ K := by have := mem_range.mp ha; omega
      refine Eq.trans ?_ (sum_supported ha' (fun q r => b q r a * I q r)
        (fun q r h => by rw [hb q r a ha' h, zero_mul])).symm
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro r _
      by_cases h : q+r ≤ a
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, hb q r a ha' (by omega), zero_mul]
    calc
      _ = ∑ a ∈ S, ∑ q ∈ S, ∑ r ∈ S, u^a * (b q r a * I q r) := by
        apply sum_congr rfl
        intro a ha
        rw [hpol a ha]
        simp only [mul_sum]
      _ = ∑ q ∈ S, ∑ r ∈ S, ∑ a ∈ S, u^a * (b q r a * I q r) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro q _
        rw [sum_comm]
      _ = _ := by simp only [W, sum_mul, mul_assoc]
  change |(∑ q ∈ S, ∑ r ∈ S, G q r * I q r) - _| ≤ _
  rw [hrewrite, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ q ∈ S, ∑ r ∈ S, |(G q r - W q r) * I q r| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _ ∈ S, ∑ _ ∈ S, E * u^(K+1) * M := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro r hr
      rw [abs_mul]
      exact mul_le_mul (he q r hq hr)
        (hI q (by have := mem_range.mp hq; omega) r (by have := mem_range.mp hr; omega))
        (abs_nonneg _) (mul_nonneg (zero_le_one.trans hE) (pow_nonneg hu _))
    _ = _ := by simp only [sum_const, nsmul_eq_mul, S, card_range, Nat.cast_add, Nat.cast_one]; ring

end KPZ.Futures
