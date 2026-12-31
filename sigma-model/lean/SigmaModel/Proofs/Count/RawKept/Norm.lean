module

public import SigmaModel.Statements.Count.NearParts
public import SigmaModel.Proofs.Tools.JetLe.Basic

/-! Weighted norms of finitely supported coefficient comparisons (L7062–L7092). -/

public section

namespace SigmaModel.CountRawKept

open scoped ENNReal Classical

variable {n : ℕ} {G : Type} [AddCommGroup G] {T : Periods G}
  {M A : ℕ} {u p ε : ℝ}

/-- A finite anchored list with controlled jets and loads gives a weighted smooth norm bound. -/
theorem smoothNorm_finite (F : TermFamily ℂ n G) (N : ℕ) (hp : 0 ≤ p)
    (h : ∀ o : G, ∃ keys : Finset (Finset G × Finset (EdgeOf G)),
      keys.card ≤ N ∧ (∀ k ∈ keys, T.load M k.1 ≤ A ∧
        T.JetLe 7 u o k.2 (F o k.1 k.2) ε) ∧
      (∀ k ∉ keys, F o k.1 k.2 = 0)) :
    CountRemainder.smoothNorm T 7 M u p F ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (p * A) * ε) := by
  unfold CountRemainder.smoothNorm
  apply iSup_le
  intro o
  obtain ⟨keys, hk, hj, hz⟩ := h o
  rw [tsum_eq_sum (s := keys)]
  · calc
      _ ≤ ∑ _k ∈ keys, ENNReal.ofReal (Real.exp (p * A) * ε) := by
        apply Finset.sum_le_sum
        intro k hkey
        obtain ⟨hl, hj⟩ := hj k hkey
        have hjet : CountRemainder.jet T 7 u o k.2 (F o k.1 k.2) ≤ ENNReal.ofReal ε :=
          iInf_le (fun x : {N : ℝ // T.JetLe 7 u o k.2 (F o k.1 k.2) N} =>
            ENNReal.ofReal x.val) ⟨ε, hj⟩
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hjet
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hp)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul' (by exact_mod_cast hk) le_rfl
  · intro k hk
    rw [hz k hk]
    have hzero : CountRemainder.jet T 7 u o k.2 (0 : Config G n → ℂ) = 0 := by
      apply le_antisymm _ bot_le
      exact (iInf_le (fun x : {N : ℝ // T.JetLe 7 u o k.2
        (0 : Config G n → ℂ) N} => ENNReal.ofReal x.val)
        ⟨0, Tools.jetLe_zero⟩).trans_eq ENNReal.ofReal_zero
    rw [hzero, mul_zero]

/-- A finite site list with controlled values and loads gives a weighted cover norm bound. -/
theorem coverNorm_finite (F : WeightFamily ℂ n G) (N : ℕ) (hp : 0 ≤ p)
    (h : ∀ o : G, ∃ keys : Finset (Finset G × Finset (EdgeOf G)),
      keys.card ≤ N ∧ (∀ k ∈ keys, T.load M k.1 ≤ A ∧
        ∀ q, ‖F k.1 k.2 q‖ ≤ ε) ∧
      (∀ k ∉ keys, o ∈ k.1 → F k.1 k.2 = 0)) :
    CountRemainder.coverNorm T M p F ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (p * A) * ε) := by
  unfold CountRemainder.coverNorm
  apply iSup_le
  intro o
  obtain ⟨keys, hk, hv, hz⟩ := h o
  rw [tsum_eq_sum (s := keys)]
  · calc
      _ ≤ ∑ _k ∈ keys, ENNReal.ofReal (Real.exp (p * A) * ε) := by
        apply Finset.sum_le_sum
        intro k hkey
        obtain ⟨hl, hv⟩ := hv k hkey
        split_ifs
        · rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
          apply mul_le_mul'
          · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hp))
          · apply iSup_le
            intro q
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hv q)
        · exact bot_le
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul' (by exact_mod_cast hk) le_rfl
  · intro k hk
    split_ifs with ho
    · simp [hz k hk ho]
    · rfl

end SigmaModel.CountRawKept
