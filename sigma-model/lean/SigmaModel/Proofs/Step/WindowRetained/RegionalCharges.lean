module

public import SigmaModel.Proofs.Step.WindowRetained.TermCharge

/-! Summing the numerical exponent budgets over all admitted labels in a finite
region costs a polynomial in its site count, LowWindowRetainedBound, L2030–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset ExpMatrixTerms ExpPolynomialTerms

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The bound for all distinct keys of one retained kind. -/
theorem regional_term_charge (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (L : Finset (G' × Finset G')) (k : TermKind) (T : ℝ)
    (hT : 1 ≤ T) (hk : k.order = 2 ∨ (k.order = 4 ∧ k ≠ .smooth))
    (hL : ∀ l ∈ L, l.1 ∈ B ∧ l.2 ⊆ B)
    (hB : (B.card : ℝ) ≤ T) (hS : ((X.sites B).card : ℝ) ≤ T)
    (hcharge : ∀ p ∈ polyOrders, Summable (charge X.poly p) ∧
      ∑' r, charge X.poly p r ≤ T) :
    ∑ l ∈ L, termCharge X k l.1 l.2 ≤ 5 * T ^ 6 := by
  have hT₀ := zero_le_one.trans hT
  rcases hk with hk | hk
  · rw [order_two_kind_iff] at hk
    rcases hk with rfl | rfl | rfl
    · simp only [termCharge,← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have hcard : (L.filter (fun l => l.2 = ∅)).card ≤ B.card := by
        apply card_le_card_of_injOn Prod.fst
        · exact fun l hl => (hL l (mem_filter.mp hl).1).1
        · intro a ha b hb h
          exact Prod.ext h ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      calc
        _ ≤ T := (show ((L.filter (fun l => l.2 = ∅)).card : ℝ) ≤ B.card by
          exact_mod_cast hcard).trans hB
        _ ≤ T^6 := le_self_pow₀ hT (by decide)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
    · simp only [termCharge,Fin.val_zero,zero_add,mul_one,sum_add_distrib]
      have h₂ := regional_walk_count X hg hc B L 2 (fun l hl => (hL l hl).2)
      have h₃ := regional_walk_count X hg hc B L 3 (fun l hl => (hL l hl).2)
      calc
        _ ≤ T^3 + T^4 := add_le_add (h₂.trans (by gcongr)) (h₃.trans (by gcongr))
        _ ≤ T^6 + T^6 := add_le_add (pow_le_pow_right₀ hT (by decide))
          (pow_le_pow_right₀ hT (by decide))
        _ ≤ _ := by nlinarith only [pow_nonneg hT₀ 6]
    · simp only [termCharge]
      rw [sum_comm]
      have h (p : ℕ × ℕ) (hp : p ∈ polyOrders.filter (·.1 = (0:Fin 2).val+1)) :
          ∑ l ∈ L, grouped X p l ≤ T^2 := by
        have hs := regional_grouped X B L p (hcharge p (mem_filter.mp hp).1).1
          (fun l hl => (hL l hl).1)
        exact hs.trans (by
          rw [pow_two]
          exact mul_le_mul hS (hcharge p (mem_filter.mp hp).1).2
            (tsum_nonneg fun r => charge_nonneg X.poly p r) hT₀)
      calc
        _ ≤ ∑ _ ∈ polyOrders.filter (·.1 = (0:Fin 2).val+1), T^2 := sum_le_sum h
        _ ≤ 5 * T^2 := by
          rw [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (card_filter_le polyOrders _).trans (by decide : polyOrders.card ≤ 5)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (by decide)) (by norm_num)
  · rw [order_four_kind_iff] at hk
    rcases hk with rfl | rfl
    · simp only [termCharge,Fin.val_one,sum_add_distrib]
      have h₄ := regional_walk_count X hg hc B L 4 (fun l hl => (hL l hl).2)
      have h₅ := regional_walk_count X hg hc B L 5 (fun l hl => (hL l hl).2)
      calc
        _ ≤ T^5 + T^6 := add_le_add (h₄.trans (by gcongr)) (h₅.trans (by gcongr))
        _ ≤ T^6 + T^6 := add_le_add (pow_le_pow_right₀ hT (by decide)) le_rfl
        _ ≤ _ := by nlinarith only [pow_nonneg hT₀ 6]
    · simp only [termCharge]
      rw [sum_comm]
      have h (p : ℕ × ℕ) (hp : p ∈ polyOrders.filter (·.1 = (1:Fin 2).val+1)) :
          ∑ l ∈ L, grouped X p l ≤ T^2 := by
        have hs := regional_grouped X B L p (hcharge p (mem_filter.mp hp).1).1
          (fun l hl => (hL l hl).1)
        exact hs.trans (by
          rw [pow_two]
          exact mul_le_mul hS (hcharge p (mem_filter.mp hp).1).2
            (tsum_nonneg fun r => charge_nonneg X.poly p r) hT₀)
      calc
        _ ≤ ∑ _ ∈ polyOrders.filter (·.1 = (1:Fin 2).val+1), T^2 := sum_le_sum h
        _ ≤ 5 * T^2 := by
          rw [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (card_filter_le polyOrders _).trans (by decide : polyOrders.card ≤ 5)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (by decide)) (by norm_num)

end SigmaModel.WindowRetained

