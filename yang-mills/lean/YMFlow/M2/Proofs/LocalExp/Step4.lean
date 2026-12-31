module

public import YMFlow.M2.Proofs.LocalExp.Numeric

/-!
# p.local, Step 4 (12:356-360): the arithmetic

With `s = β^{-1/2}`, `n = 2q+3` and `i_* = ⌈(q+2)c^{-1} log β⌉`: the bound of Step 2 for `E_m[F] - T_0`,
the bounds (e.localstep) for `T_i - T_{i+1}`, `i < i_*`, where `T_i = Σ_{j≤n} s^j E[P_{i,j}(B_{m+i})]`, the
bounds `|E[P_{i_*,j}(B_{m+i_*})] - P_{i_*,j}(0)|` and `|P_{i_*,j}(0) - lim_i P_{i,j}(0)|` of
`(1+i_*)^p e^{-ci_*}` times a power of `log β`, the vanishing of the odd limits and the identification of
the even ones with `f_{m,j'}` give `|E_m[F] - Σ_{j'≤q} f_{m,j'} β^{-j'}| ≤ Cβ^{-q-1}`. Everything here is
real arithmetic; the probabilistic inputs are hypotheses.
-/

public section

namespace YMFlow.M2.Proofs.LocalExp

/-- If the odd terms vanish, `Σ_{j<2k} s^j L_j = Σ_{j'<k} s^{2j'} L_{2j'}`. -/
theorem sum_even (L : ℕ → ℝ) (s : ℝ) :
    ∀ k : ℕ, (∀ j, j < 2 * k → Odd j → L j = 0) →
      ∑ j ∈ Finset.range (2 * k), s ^ j * L j = ∑ j ∈ Finset.range k, s ^ (2 * j) * L (2 * j)
  | 0, _ => by simp
  | k + 1, h => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_even L s k (fun j hj ho => h j (by omega) ho), Finset.sum_range_succ,
      h (2 * k + 1) (by omega) ⟨k, rfl⟩]
    ring

/-- The number of steps: `1 + i_* ≤ (2 + (q+2)/c)(1 + log β)`. -/
theorem steps_le (q : ℕ) {c β : ℝ} (hc : 0 < c) (hβ : 1 ≤ β) :
    1 + (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ) ≤ (2 + ((q : ℝ) + 2) / c) * (1 + Real.log β) := by
  have hl : 0 ≤ Real.log β := Real.log_nonneg hβ
  have ha : 0 ≤ ((q : ℝ) + 2) / c := by positivity
  have := Nat.ceil_lt_add_one (mul_nonneg ha hl)
  nlinarith

/-- `(1 + i_*) β^{-q-7/4} ≤ Cβ^{-q-1}`. -/
theorem num_steps (q : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 ≤ β →
      (1 + (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ)) * β ^ (-((q : ℝ) + 7 / 4)) ≤
        C * β ^ (-((q : ℝ) + 1)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := log_pow_le 1 (r := 3 / 4) (by norm_num)
  refine ⟨(2 + ((q : ℝ) + 2) / c) * C₁, by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith
  have h := steps_le q hc hβ
  have h1 := h₁ β hβ
  rw [pow_one] at h1
  have hp := Real.rpow_pos_of_pos hβ0 (-((q : ℝ) + 7 / 4))
  have ha : 0 ≤ 2 + ((q : ℝ) + 2) / c := by positivity
  calc _ ≤ ((2 + ((q : ℝ) + 2) / c) * (1 + Real.log β)) * β ^ (-((q : ℝ) + 7 / 4)) :=
        mul_le_mul_of_nonneg_right h hp.le
    _ ≤ ((2 + ((q : ℝ) + 2) / c) * (C₁ * β ^ (3 / 4 : ℝ))) * β ^ (-((q : ℝ) + 7 / 4)) := by
        gcongr
    _ = (2 + ((q : ℝ) + 2) / c) * C₁ * (β ^ (3 / 4 : ℝ) * β ^ (-((q : ℝ) + 7 / 4))) := by ring
    _ = _ := by rw [← Real.rpow_add hβ0]; ring_nf

/-- `(1 + i_*)^P e^{-ci_*} (1 + log β)^K ≤ Cβ^{-q-1}`. -/
theorem num_tail (q P K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 ≤ β →
      (1 + (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ)) ^ P *
          Real.exp (-(c * (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ))) * (1 + Real.log β) ^ K ≤
        C * β ^ (-((q : ℝ) + 1)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := log_pow_le (P + K) (r := 1) one_pos
  refine ⟨(2 + ((q : ℝ) + 2) / c) ^ P * C₁, by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hl : 0 ≤ Real.log β := Real.log_nonneg hβ
  set I : ℝ := (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ)
  have hI : ((q : ℝ) + 2) / c * Real.log β ≤ I := Nat.le_ceil _
  have he := exp_steps_le (a := (q : ℝ) + 2) hc hβ0 hI
  have h1 : (1 + I) ^ P ≤ ((2 + ((q : ℝ) + 2) / c) * (1 + Real.log β)) ^ P :=
    pow_le_pow_left₀ (by positivity) (steps_le q hc hβ) P
  have h2 := h₁ β hβ
  rw [Real.rpow_one] at h2
  have hE := Real.exp_pos (-(c * I))
  calc (1 + I) ^ P * Real.exp (-(c * I)) * (1 + Real.log β) ^ K
      ≤ ((2 + ((q : ℝ) + 2) / c) * (1 + Real.log β)) ^ P * β ^ (-((q : ℝ) + 2)) *
          (1 + Real.log β) ^ K := by gcongr
    _ = (2 + ((q : ℝ) + 2) / c) ^ P * ((1 + Real.log β) ^ (P + K)) * β ^ (-((q : ℝ) + 2)) := by
        rw [mul_pow, pow_add]; ring
    _ ≤ (2 + ((q : ℝ) + 2) / c) ^ P * (C₁ * β) * β ^ (-((q : ℝ) + 2)) := by gcongr
    _ = (2 + ((q : ℝ) + 2) / c) ^ P * C₁ * (β ^ (1 : ℝ) * β ^ (-((q : ℝ) + 2))) := by
        rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hβ0]; ring_nf

/-- The real power `β^{-k}` with an integer exponent is the integer power. -/
theorem rpow_neg_nat (β : ℝ) (k : ℕ) : β ^ (-((k : ℝ))) = β ^ (-(k : ℤ)) := by
  rw [← Real.rpow_intCast]; push_cast; rfl

/-- `(β^{-1/2})^{2j} = β^{-j}` for `β > 0`. -/
theorem half_pow (β : ℝ) (hβ : 0 < β) (j : ℕ) : (β ^ (-(1 / 2 : ℝ))) ^ (2 * j) = β ^ (-(j : ℤ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le, ← rpow_neg_nat]; push_cast; ring_nf

/-- **Step 4** (12:356-360), the arithmetic: the bounds of Steps 2 and 3 at the levels `i < i_*`, the
bounds of l.localcoeff (ii) and (e.bmoments) at `i_*`, the vanishing of the odd limits and the
identification of the even ones give (e.localexp). -/
theorem step4 (q P K : ℕ) {c : ℝ} (hc : 0 < c) (A₂ A₃ A₄ A₅ Lb : ℝ) (hA₃ : 0 ≤ A₃) :
    ∃ C : ℝ, ∀ β : ℝ, 1 ≤ β → ∀ (E : ℝ) (T : ℕ → ℝ) (e p L f : ℕ → ℝ),
      |E - T 0| ≤ A₂ * β ^ (-((q : ℝ) + 7 / 4)) →
      (∀ i < ⌈((q : ℝ) + 2) / c * Real.log β⌉₊, |T i - T (i + 1)| ≤ A₃ * β ^ (-((q : ℝ) + 7 / 4))) →
      T ⌈((q : ℝ) + 2) / c * Real.log β⌉₊ =
        ∑ j ∈ Finset.range (2 * q + 4), (β ^ (-(1 / 2 : ℝ))) ^ j * e j →
      (∀ j < 2 * q + 4, |e j - p j| ≤ A₄ * ((1 + (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ)) ^ P *
          Real.exp (-(c * (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ))) * (1 + Real.log β) ^ K)) →
      (∀ j < 2 * q + 4, |p j - L j| ≤ A₅ * ((1 + (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ)) ^ P *
          Real.exp (-(c * (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ))) * (1 + Real.log β) ^ K)) →
      (∀ j < 2 * q + 4, Odd j → L j = 0) → (∀ j ≤ q, L (2 * j) = f j) → |L (2 * q + 2)| ≤ Lb →
      |E - ∑ j ∈ Finset.range (q + 1), f j * β ^ (-(j : ℤ))| ≤ C * β ^ (-((q : ℤ) + 1)) := by
  obtain ⟨Ca, hCa, ha⟩ := num_steps q hc
  obtain ⟨Cb, hCb, hb⟩ := num_tail q P K hc
  refine ⟨|A₂| + A₃ * Ca + (2 * q + 4) * (|A₄| + |A₅|) * Cb + |Lb|, ?_⟩
  intro β hβ E T e p L f h2 h3 hT h4 h5 hodd heven hLb
  have hβ0 : 0 < β := by linarith
  set I := ⌈((q : ℝ) + 2) / c * Real.log β⌉₊ with hIdef
  set X := (1 + (I : ℝ)) ^ P * Real.exp (-(c * (I : ℝ))) * (1 + Real.log β) ^ K with hX
  set s := β ^ (-(1 / 2 : ℝ)) with hs
  set R := β ^ (-((q : ℝ) + 1)) with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hβ0 _
  have hRz : β ^ (-((q : ℤ) + 1)) = R := by
    have := rpow_neg_nat β (q + 1)
    push_cast at this
    rw [hR, this]
  rw [hRz]
  have hs0 : 0 < s := Real.rpow_pos_of_pos hβ0 _
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ (by norm_num)
  have hsj : ∀ j : ℕ, 0 ≤ s ^ j ∧ s ^ j ≤ 1 := fun j => ⟨pow_nonneg hs0.le j, pow_le_one₀ hs0.le hs1⟩
  have hR7 : 0 ≤ β ^ (-((q : ℝ) + 7 / 4)) := (Real.rpow_pos_of_pos hβ0 _).le
  -- telescoping over the steps
  have htel : |T 0 - T I| ≤ I * (A₃ * β ^ (-((q : ℝ) + 7 / 4))) := by
    rw [← Finset.sum_range_sub' T I]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i hi => h3 i (Finset.mem_range.1 hi)).trans ?_
    simp
  -- the sum with the limits
  have hlim : ∑ j ∈ Finset.range (2 * q + 4), s ^ j * L j =
      ∑ j ∈ Finset.range (q + 1), f j * β ^ (-(j : ℤ)) + R * L (2 * q + 2) := by
    rw [show 2 * q + 4 = 2 * (q + 2) by ring, sum_even L s (q + 2) (fun j hj ho => hodd j (by omega) ho),
      Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [heven j (by simp at hj; omega), half_pow β hβ0 j]; ring
    · rw [half_pow β hβ0, ← hRz, show 2 * (q + 1) = 2 * q + 2 by ring]; push_cast; ring
  have hdiff : |∑ j ∈ Finset.range (2 * q + 4), s ^ j * e j - ∑ j ∈ Finset.range (2 * q + 4), s ^ j * L j|
      ≤ (2 * q + 4) * ((|A₄| + |A₅|) * X) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hX0 : 0 ≤ X := by
      have := Real.log_nonneg hβ
      exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (pow_nonneg (by linarith) _)
    have : ∀ j ∈ Finset.range (2 * q + 4), |s ^ j * e j - s ^ j * L j| ≤ (|A₄| + |A₅|) * X := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      rw [← mul_sub, abs_mul, abs_of_nonneg (hsj j).1]
      have h45 : |e j - L j| ≤ (|A₄| + |A₅|) * X := by
        have := abs_sub_le (e j) (p j) (L j)
        have a4 := (h4 j hj').trans (mul_le_mul_of_nonneg_right (le_abs_self A₄) hX0)
        have a5 := (h5 j hj').trans (mul_le_mul_of_nonneg_right (le_abs_self A₅) hX0)
        linarith
      calc s ^ j * |e j - L j| ≤ 1 * ((|A₄| + |A₅|) * X) :=
            mul_le_mul (hsj j).2 h45 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hXb := hb β hβ
  have hIa := ha β hβ
  rw [← hT] at hdiff
  rw [hlim] at hdiff
  have hLR : |R * L (2 * q + 2)| ≤ |Lb| * R := by
    rw [abs_mul, abs_of_pos hR0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hLb.trans (le_abs_self _)) hR0.le
  have key : |E - ∑ j ∈ Finset.range (q + 1), f j * β ^ (-(j : ℤ))| ≤
      |E - T 0| + |T 0 - T I| +
        |T I - (∑ j ∈ Finset.range (q + 1), f j * β ^ (-(j : ℤ)) + R * L (2 * q + 2))| +
          |R * L (2 * q + 2)| := by
    have := abs_sub_le E (T 0) (T I)
    have := abs_sub_le (T I) (∑ j ∈ Finset.range (q + 1), f j * β ^ (-(j : ℤ)) + R * L (2 * q + 2))
      (∑ j ∈ Finset.range (q + 1), f j * β ^ (-(j : ℤ)))
    have := abs_sub_le E (T I) (∑ j ∈ Finset.range (q + 1), f j * β ^ (-(j : ℤ)))
    rw [show ∑ j ∈ Finset.range (q + 1), f j * β ^ (-(j : ℤ)) + R * L (2 * q + 2) -
        ∑ j ∈ Finset.range (q + 1), f j * β ^ (-(j : ℤ)) = R * L (2 * q + 2) by ring] at *
    linarith
  have hR74 : β ^ (-((q : ℝ) + 7 / 4)) ≤ R := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have hA2 : |E - T 0| ≤ |A₂| * R :=
    h2.trans (mul_le_mul (le_abs_self _) hR74 hR7 (abs_nonneg _))
  have hIt : (I : ℝ) * (A₃ * β ^ (-((q : ℝ) + 7 / 4))) ≤ A₃ * (Ca * R) := by
    have : (I : ℝ) * β ^ (-((q : ℝ) + 7 / 4)) ≤ Ca * R := by
      refine le_trans ?_ hIa
      nlinarith
    nlinarith
  have hXt : (2 * q + 4 : ℝ) * ((|A₄| + |A₅|) * X) ≤ (2 * q + 4) * (|A₄| + |A₅|) * (Cb * R) := by
    rw [mul_assoc]
    gcongr
  calc _ ≤ _ := key
    _ ≤ |A₂| * R + A₃ * (Ca * R) + (2 * q + 4) * (|A₄| + |A₅|) * (Cb * R) + |Lb| * R := by
        linarith
    _ = _ := by ring

end YMFlow.M2.Proofs.LocalExp
