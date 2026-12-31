module

public import YMFlow.M1.Proofs.Kcompare.Large

/-!
# Kcompare, helper: the asymptotic inequalities of the assembly (Step 4)

For `α` large, with `ℓ = log α`: `e^{ℓ^{10} - ℓ^{11}} ≤ α^{-3}`; `ℓ^{10} ≤ (log β')^{11}` when
`β' ≥ α/2`; the tail `C'β'^{C'} e^{-c'R/(1 + log²β')} ≤ α^{-1/2}` when `R ≥ (ℓ^6-3)/2`, `1 ≤ β' ≤ α`;
and `α^{-1/2} ℓ^{27} ≤ δ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

theorem log_ge_of_ge {L₀ α : ℝ} (h : Real.exp L₀ ≤ α) : L₀ ≤ Real.log α := by
  have hα : 0 < α := lt_of_lt_of_le (Real.exp_pos _) h
  rw [← Real.log_exp L₀]
  exact Real.log_le_log (Real.exp_pos _) h

theorem rpow_nat' (x : ℝ) (n : ℕ) : x ^ (n : ℝ) = x ^ n := Real.rpow_natCast x n

theorem exp_neg_mul_log {α : ℝ} (hα : 0 < α) (k : ℝ) : Real.exp (-(k * Real.log α)) = α ^ (-k) := by
  rw [Real.rpow_def_of_pos hα]
  ring_nf

/-- `e^{ℓ^{10} - ℓ^{11}} ≤ α^{-3}`. -/
theorem exp_gap {α : ℝ} (hα : Real.exp 2 ≤ α) :
    Real.exp (Real.log α ^ (10 : ℝ) - Real.log α ^ ((10 : ℝ) + 1)) ≤ α ^ (-(3 : ℝ)) := by
  have hα0 : 0 < α := lt_of_lt_of_le (Real.exp_pos _) hα
  have hl := log_ge_of_ge hα
  set ℓ := Real.log α
  have e10 : ℓ ^ (10 : ℝ) = ℓ ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, rpow_nat']
  have e11 : ℓ ^ ((10 : ℝ) + 1) = ℓ ^ 11 := by
    rw [show (10 : ℝ) + 1 = ((11 : ℕ) : ℝ) by norm_num, rpow_nat']
  rw [e10, e11, ← exp_neg_mul_log hα0]
  refine Real.exp_le_exp.2 ?_
  have h1 : (2 : ℝ) ^ 9 ≤ ℓ ^ 9 := pow_le_pow_left₀ (by norm_num) hl 9
  have h2 : ℓ ^ 10 = ℓ ^ 9 * ℓ := by ring
  have h3 : ℓ ^ 11 = ℓ ^ 10 * ℓ := by ring
  have h4 : 3 * ℓ ≤ ℓ ^ 10 := by rw [h2]; nlinarith
  have h5 : ℓ ^ 10 ≤ ℓ ^ 10 * (ℓ - 1) := by
    have : 0 ≤ ℓ ^ 10 := by positivity
    nlinarith
  nlinarith

/-- `ℓ^{10} ≤ (log β')^{11}` for `β' ≥ α/2`, `α ≥ e^{2048}`. -/
theorem log_coord {α β : ℝ} (hα : Real.exp 2048 ≤ α) (hβ : α / 2 ≤ β) :
    Real.log α ^ (10 : ℝ) ≤ Real.log β ^ (11 : ℝ) := by
  have hα0 : 0 < α := lt_of_lt_of_le (Real.exp_pos _) hα
  have hl := log_ge_of_ge hα
  have hβ0 : 0 < β := lt_of_lt_of_le (by linarith) hβ
  have hlb : Real.log α - Real.log 2 ≤ Real.log β := by
    rw [← Real.log_div hα0.ne' two_ne_zero]
    exact Real.log_le_log (by linarith) hβ
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith
  have hlb' : Real.log α / 2 ≤ Real.log β := by linarith
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num,
    rpow_nat', rpow_nat']
  set ℓ := Real.log α
  have h0 : 0 ≤ ℓ / 2 := by linarith
  calc ℓ ^ 10 ≤ (ℓ / 2) ^ 11 := by
        have : (ℓ / 2) ^ 11 = ℓ ^ 10 * (ℓ / 2048) := by ring
        rw [this]
        have : 1 ≤ ℓ / 2048 := by rw [le_div_iff₀ (by norm_num)]; linarith
        have : 0 ≤ ℓ ^ 10 := by positivity
        nlinarith
    _ ≤ Real.log β ^ 11 := pow_le_pow_left₀ h0 hlb' 11

/-- `α^{-1/2} ℓ^{27} ≤ δ` for large `α`. -/
theorem small_s {δ : ℝ} (hδ : 0 < δ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ α : ℝ, A ≤ α →
    α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 27 ≤ δ := by
  obtain ⟨A₁, hA₁, h₁⟩ := log_pow_le_rpow 27 (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨max A₁ ((δ⁻¹) ^ (4 : ℝ) + 1), le_trans hA₁ (le_max_left _ _), fun α hα => ?_⟩
  have hαA : A₁ ≤ α := le_trans (le_max_left _ _) hα
  have hα0 : 0 < α := lt_of_lt_of_le (by linarith) hαA
  have h1 := h₁ α hαA
  calc α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 27 ≤ α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hα0.le _)
    _ = α ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hα0]; norm_num
    _ ≤ δ := by
        have h2 : (δ⁻¹) ^ (4 : ℝ) < α := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hα)
        have h3 : δ⁻¹ < α ^ (1 / 4 : ℝ) := by
          have := Real.rpow_lt_rpow (by positivity) h2 (by norm_num : (0 : ℝ) < 1 / 4)
          rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
            Real.rpow_one] at this
        rw [Real.rpow_neg hα0.le]
        rw [inv_lt_comm₀ hδ (Real.rpow_pos_of_pos hα0 _)] at h3
        exact h3.le

/-- **The tail of the far part**: `max(C'β'^{C'} e^{-c'R/(1+log²β')}, 0) ≤ α^{-1/2}`. -/
theorem tail_W {c' C' : ℝ} (hc' : 0 < c') : ∃ A : ℝ, 3 ≤ A ∧ ∀ α β R : ℝ, A ≤ α → 1 ≤ β → β ≤ α →
    (Real.log α ^ 6 - 3) / 2 ≤ R →
    max (C' * β ^ C' * Real.exp (-(c' * R) / (1 + Real.log β ^ 2))) 0 ≤ α ^ (-(1 / 2 : ℝ)) := by
  set K₀ : ℝ := 6 * (abs (Real.log (abs C')) + |C'| + 1) / c' + 2
  refine ⟨max 3 (Real.exp K₀), le_max_left _ _, fun α β R hα hβ1 hβα hR => ?_⟩
  have hα0 : 0 < α := by linarith [le_max_left 3 (Real.exp K₀)]
  have hl : K₀ ≤ Real.log α := log_ge_of_ge (le_trans (le_max_right _ _) hα)
  set ℓ := Real.log α
  have hK₀2 : 2 ≤ K₀ := by
    have : 0 ≤ 6 * (abs (Real.log (abs C')) + |C'| + 1) / c' := by positivity
    linarith
  have hℓ2 : 2 ≤ ℓ := le_trans hK₀2 hl
  refine max_le ?_ (Real.rpow_nonneg hα0.le _)
  rcases le_or_gt C' 0 with hC | hC
  · have : C' * β ^ C' * Real.exp (-(c' * R) / (1 + Real.log β ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC
        (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
    exact this.trans (Real.rpow_nonneg hα0.le _)
  have hlb0 : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have hlbα : Real.log β ≤ ℓ := Real.log_le_log (by linarith) hβα
  -- the exponent
  have hden : 1 + Real.log β ^ 2 ≤ 2 * ℓ ^ 2 := by nlinarith
  have hR' : ℓ ^ 6 / 4 ≤ R := by
    have : 3 ≤ ℓ ^ 6 / 2 := by
      have : (2 : ℝ) ^ 6 ≤ ℓ ^ 6 := pow_le_pow_left₀ (by norm_num) hℓ2 6
      linarith
    linarith
  have hexpo : c' * ℓ ^ 4 / 8 ≤ c' * R / (1 + Real.log β ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : c' * ℓ ^ 4 / 8 * (1 + Real.log β ^ 2) ≤ c' * ℓ ^ 4 / 8 * (2 * ℓ ^ 2) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    have h2 : c' * ℓ ^ 4 / 8 * (2 * ℓ ^ 2) = c' * (ℓ ^ 6 / 4) := by ring
    have h3 : c' * (ℓ ^ 6 / 4) ≤ c' * R := mul_le_mul_of_nonneg_left hR' hc'.le
    linarith
  have hβC : β ^ C' ≤ Real.exp (C' * ℓ) := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlbα hC.le)
  have hlogC : C' ≤ Real.exp (abs (Real.log (abs C'))) := by
    calc C' = Real.exp (Real.log C') := (Real.exp_log hC).symm
      _ ≤ Real.exp (abs (Real.log (abs C'))) := by
          rw [abs_of_pos hC]; exact Real.exp_le_exp.2 (le_abs_self _)
  -- the polynomial inequality
  have hpoly : abs (Real.log (abs C')) + C' * ℓ + ℓ / 2 ≤ c' * ℓ ^ 4 / 8 := by
    set a := abs (Real.log (abs C'))
    have ha : 0 ≤ a := abs_nonneg _
    have hK : 6 * (a + |C'| + 1) / c' ≤ ℓ := by linarith
    have hK' : 6 * (a + |C'| + 1) ≤ c' * ℓ := by
      rwa [div_le_iff₀ hc', mul_comm ℓ] at hK
    rw [abs_of_pos hC] at hK'
    have hl1 : 1 ≤ ℓ := by linarith
    have h1 : a + C' * ℓ + ℓ / 2 ≤ (a + C' + 1) * ℓ := by nlinarith
    have h2 : (a + C' + 1) * ℓ ≤ c' * ℓ ^ 2 / 6 := by
      have := mul_le_mul_of_nonneg_right hK' (by linarith : (0 : ℝ) ≤ ℓ)
      nlinarith
    have h4 : 4 * ℓ ^ 2 ≤ ℓ ^ 4 := by
      have : (4 : ℝ) ≤ ℓ ^ 2 := by nlinarith
      have h5 : ℓ ^ 4 = ℓ ^ 2 * ℓ ^ 2 := by ring
      rw [h5]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h3 : c' * ℓ ^ 2 / 6 ≤ c' * ℓ ^ 4 / 8 := by
      have := mul_le_mul_of_nonneg_left h4 hc'.le
      have : 0 ≤ c' * ℓ ^ 2 := by positivity
      nlinarith
    linarith
  have hneg : -(c' * R) / (1 + Real.log β ^ 2) ≤ -(c' * ℓ ^ 4 / 8) := by
    rw [neg_div]; exact neg_le_neg hexpo
  calc C' * β ^ C' * Real.exp (-(c' * R) / (1 + Real.log β ^ 2))
      ≤ Real.exp (abs (Real.log (abs C'))) * Real.exp (C' * ℓ) * Real.exp (-(c' * ℓ ^ 4 / 8)) :=
        mul_le_mul (mul_le_mul hlogC hβC (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
          (Real.exp_le_exp.2 hneg) (Real.exp_pos _).le (by positivity)
    _ = Real.exp (abs (Real.log (abs C')) + C' * ℓ - c' * ℓ ^ 4 / 8) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(1 / 2 * ℓ)) := Real.exp_le_exp.2 (by linarith)
    _ = α ^ (-(1 / 2 : ℝ)) := exp_neg_mul_log hα0 _

end YMFlow.M1.Kcompare
