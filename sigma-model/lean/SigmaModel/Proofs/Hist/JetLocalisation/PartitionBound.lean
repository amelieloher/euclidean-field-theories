module

public import SigmaModel.Proofs.Hist.Insertion.Jets
import SigmaModel.Proofs.Entropy.Cumulant.ProductBound

/-! Comparing the energy partition polynomial in `HistoryJetLocalisation`, P2:L2262. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open HistoryInsertionSmallness

theorem partition_sum_sub_le {m : ℕ} (hm : m ≤ 9) (A : Finset (Fin m))
    (f g : Finset (Fin m) → ℝ) {D ε : ℝ} (hD : 1 ≤ D) (he : 0 ≤ ε)
    (hf : ∀ K, K.Nonempty → |f K| ≤ D) (hg : ∀ K, K.Nonempty → |g K| ≤ D)
    (hd : ∀ K, K.Nonempty → |f K - g K| ≤ ε) :
    |(∑ Q : Finpartition A, ∏ K ∈ Q.parts, f K) -
      ∑ Q : Finpartition A, ∏ K ∈ Q.parts, g K| ≤
      partitionCount * (9 * D ^ 9 * ε) := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (Q : Finpartition A) :
      |(∏ K ∈ Q.parts, f K) - ∏ K ∈ Q.parts, g K| ≤ 9 * D ^ 9 * ε := by
    have hn : Q.parts.card ≤ 9 :=
      (Q.card_parts_le_card.trans ((Finset.card_le_univ A).trans (by simp))).trans hm
    have h := EntropyCumulant.norm_prod_sub_le Q.parts f g hD he
      (fun K hK => by rw [Real.norm_eq_abs]; exact hf K (Q.nonempty_of_mem_parts hK))
      (fun K hK => by rw [Real.norm_eq_abs]; exact hg K (Q.nonempty_of_mem_parts hK))
      (fun K hK => by rw [Real.norm_eq_abs]; exact hd K (Q.nonempty_of_mem_parts hK))
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by exact_mod_cast hn) (pow_le_pow_right₀ hD hn)
        (by positivity) (by norm_num)) he)
  refine (Finset.sum_le_sum fun Q _ => h Q).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_partition_le hm A) (by positivity)

end SigmaModel.HistoryJetLocalisation
