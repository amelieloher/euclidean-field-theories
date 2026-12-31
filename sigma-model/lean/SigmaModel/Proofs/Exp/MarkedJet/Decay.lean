module

public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Proofs.Exp.MarkedValue.Scales

/-! # MarkedJet: absorption of the polynomial and per-site jet costs (L1576) -/

public section

namespace SigmaModel.MarkedJets

private theorem large_p {p K M : ℝ} (hK : 100 ≤ K) (hM : 1 ≤ M)
    (hp : 1000 * K ^ 4 * M ^ 4 ≤ p) :
    M ≤ p ∧ K ≤ p ∧ 512000 * K ^ 2 * M ^ 2 ≤ p := by
  have hK₁ : 1 ≤ K := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hM₀ : 0 ≤ M := by linarith
  have h₁ : M ≤ M ^ 4 := by simpa using pow_le_pow_right₀ hM (by decide : 1 ≤ 4)
  have h₂ : K ≤ K ^ 4 := by simpa using pow_le_pow_right₀ hK₁ (by decide : 1 ≤ 4)
  have hk₄ : 1 ≤ K ^ 4 := one_le_pow₀ hK₁
  have hm₄ : 1 ≤ M ^ 4 := one_le_pow₀ hM
  refine ⟨h₁.trans ((le_mul_of_one_le_left (by positivity) (by linarith :
    1 ≤ 1000 * K ^ 4)).trans hp), h₂.trans ?_, ?_⟩
  · calc
      _ ≤ (1000 * K ^ 4) * M ^ 4 := by
        apply ge_trans (le_mul_of_one_le_right (by positivity) hm₄)
        nlinarith only [pow_nonneg hK₀ 4]
      _ ≤ _ := hp
  · have hK₂ : 512 ≤ K ^ 2 := by nlinarith
    have hM₂ : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have hh : 512000 ≤ 1000 * K ^ 2 * M ^ 2 := by
      have ht := mul_le_mul_of_nonneg_left hK₂ (by positivity : 0 ≤ (1000 : ℝ))
      norm_num at ht
      exact ht.trans (le_mul_of_one_le_right (by positivity) hM₂)
    calc
      _ ≤ (1000 * K ^ 2 * M ^ 2) * K ^ 2 * M ^ 2 := by gcongr
      _ = 1000 * K ^ 4 * M ^ 4 := by ring
      _ ≤ _ := hp

private theorem numerical_cost {p K M Q : ℝ} {j k : ℕ}
    (hK : 100 ≤ K) (hM : 1 ≤ M) (hp : 1 ≤ p) (hQp : 0 < Q) (hQ : Real.log Q ≤ 7 * p)
    (hj : 1 ≤ j) (hk : (k : ℝ) ≤ 257 * K * M ^ 2 * j)
    (hbig : 512000 * K ^ 2 * M ^ 2 ≤ p) :
    (Q * (1 + (j : ℝ))) ^ 1530 * Q ^ k ≤ Real.exp (p ^ 2 / (32 * K) * j) := by
  have hj₁ : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hK₀ : 0 < K := by linarith
  have hQj : 0 < Q * (1 + (j : ℝ)) := by positivity
  have hQ' : Real.log (Q * (1 + (j : ℝ))) ≤ 8 * p * j := by
    rw [Real.log_mul hQp.ne' (by positivity)]
    have h₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + j by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hj₁ (by linarith : 0 ≤ 7 * p)
    have h₃ := mul_le_mul_of_nonneg_right hp hj₀
    linarith only [hQ, h₁, h₂, h₃]
  have he₁ : (Q * (1 + (j : ℝ))) ^ (1530 : ℕ) =
      Real.exp ((1530 : ℕ) * Real.log (Q * (1 + (j : ℝ)))) := by
    rw [Real.exp_nat_mul, Real.exp_log hQj]
  have he₂ : Q ^ k = Real.exp (k * Real.log Q) := by rw [Real.exp_nat_mul, Real.exp_log hQp]
  rw [he₁, he₂, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hcost₁ : (k : ℝ) * Real.log Q ≤ 257 * K * M ^ 2 * j * (7 * p) :=
    (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg k)).trans
      (mul_le_mul_of_nonneg_right hk (by positivity))
  have hcost₂ := mul_le_mul_of_nonneg_left hQ' (show (0 : ℝ) ≤ 1530 by norm_num)
  have hcost : (1530 : ℝ) * (8 * p * j) + 257 * K * M ^ 2 * j * (7 * p) ≤
      16000 * K * M ^ 2 * p * j := by
    have hK₁ : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 100).trans hK
    have hh : 1 ≤ K * M ^ 2 := one_le_mul_of_one_le_of_one_le hK₁ (one_le_pow₀ hM)
    calc
      _ = (12240 + 1799 * K * M ^ 2) * (p * j) := by ring
      _ ≤ (16000 * K * M ^ 2) * (p * j) :=
        mul_le_mul_of_nonneg_right (by linarith only [hh]) (by positivity)
      _ = _ := by ring
  have hfinal : 16000 * K * M ^ 2 * p * j ≤ p ^ 2 / (32 * K) * j := by
    calc
      _ = (512000 * K ^ 2 * M ^ 2 * (p * j)) / (32 * K) := by field_simp; ring
      _ ≤ (p * (p * j)) / (32 * K) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbig (by positivity))
          (by positivity)
      _ = _ := by ring
  linarith only [hcost₁, hcost₂, hcost, hfinal]

/-- All eight derivatives cost a polynomial in the number of marks and step parameters,
and a bounded power of the step budget per tested site. -/
theorem decay_budget {X : StepData} {K : ℝ} {m j k : ℕ}
    (hK : 100 ≤ K) (hj : 1 ≤ j)
    (h : X.IsLarge (m + 4) (1000 * K ^ 4)) (hlog : Real.log X.b ≤ X.M + 2)
    (hk : (k : ℝ) ≤ 257 * K * (X.M : ℝ) ^ 2 * j) :
    (K * X.b * X.big * (1 + (j : ℝ))) ^ 1530 * (K * X.b * X.big) ^ k ≤
      Real.exp (X.p ^ 2 / (32 * K) * j) := by
  have hK₁ : 1 ≤ K := by linarith
  have hK₀ : 0 < K := by linarith
  have hM₁ : 1 ≤ (X.M : ℝ) := by
    have h' := h.range.1
    nlinarith [one_le_pow₀ hK₁ (n := 4)]
  have hp : 1000 * K ^ 4 * (X.M : ℝ) ^ 4 ≤ X.p :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM₁ (by omega : 4 ≤ m + 4))
      (by positivity : 0 ≤ 1000 * K ^ 4)).trans h.cost
  obtain ⟨hM_p, hK_p, hbig⟩ := large_p hK hM₁ hp
  have hb : 0 < X.b := zero_lt_one.trans_le h.normal.strength
  have hbig' : 0 < X.big := zero_lt_one.trans_le h.normal.big
  have hQ : Real.log (K * X.b * X.big) ≤ 7 * X.p := by
    rw [Real.log_mul (mul_ne_zero hK₀.ne' hb.ne') hbig'.ne', Real.log_mul hK₀.ne' hb.ne']
    have h₁ := Real.log_le_sub_one_of_pos hK₀
    have h₂ := Real.log_le_sub_one_of_pos hbig'
    have he : X.big = 1 + X.M + X.p := rfl
    rw [he] at h₂ ⊢
    linarith only [h₁, h₂, hlog, hM_p, hK_p, h.one_le_p]
  exact numerical_cost hK hM₁ h.one_le_p (by positivity) hQ hj hk hbig

end SigmaModel.MarkedJets
