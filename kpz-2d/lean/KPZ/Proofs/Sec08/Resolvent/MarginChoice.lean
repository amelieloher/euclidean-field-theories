module

public import KPZ.Statements.Window

/-!
# Choosing the margin

The cutoff split and the order of the choices of `δ` and `λ` follow
Step 3 of the proof of Lemma 8.4.
-/

namespace KPZ

public theorem resolvent_choose_margin {C₀ A B : ℝ} (hC₀ : 1 ≤ C₀) (hA : 0 ≤ A) :
    ∃ lam c : ℝ, 1 ≤ lam ∧ 0 < c ∧
      ∀ {d v : ℝ}, Window C₀ d v →
        min ((4 * Real.pi)⁻¹ * Real.log (lam⁻¹ / min (d ^ 2) lam⁻¹) + A)
          (B / (lam * d ^ 2)) ≤ 1 / v - c := by
  let δ := Real.exp (-(2 * Real.pi * (A + C₀ + 1)))
  have hδ : 0 < δ := Real.exp_pos _
  have hδ₁ : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let lam := max (δ ^ 2)⁻¹ (2 * C₀ * B / δ ^ 2)
  have hlam₁ : 1 ≤ lam :=
    ((one_le_inv₀ (show 0 < δ ^ 2 by positivity)).2 (by nlinarith)).trans (le_max_left _ _)
  have hlam₀ : 0 < lam := by linarith
  let c := (2 * C₀)⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have hc₁ : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨lam, c, hlam₁, hc, ?_⟩
  intro d v hw
  have hd := hw.d_pos
  by_cases h : d < δ
  · have hlamd : lam⁻¹ ≤ δ ^ 2 := by
      simpa only [inv_inv] using
        inv_anti₀ (show 0 < (δ ^ 2)⁻¹ by positivity) (show (δ ^ 2)⁻¹ ≤ lam from le_max_left _ _)
    have hlog' : lam⁻¹ / min (d ^ 2) lam⁻¹ ≤ (δ / d) ^ 2 := by
      rw [div_pow]
      rcases le_total (d ^ 2) lam⁻¹ with h₁ | h₂
      · rw [min_eq_left h₁]
        exact div_le_div_of_nonneg_right hlamd (sq_nonneg d)
      · rw [min_eq_right h₂, div_self (inv_ne_zero hlam₀.ne')]
        exact (le_div_iff₀ (show 0 < d ^ 2 by positivity)).2 (by
          rw [one_mul]
          exact pow_le_pow_left₀ hd.le h.le 2)
    have hlog : Real.log (lam⁻¹ / min (d ^ 2) lam⁻¹) ≤ Real.log ((δ / d) ^ 2) :=
      Real.log_le_log (div_pos (by positivity) (lt_min (by positivity) (by positivity))) hlog'
    have hδlog : Real.log δ = -(2 * Real.pi * (A + C₀ + 1)) := Real.log_exp _
    have hcalc :
        (4 * Real.pi)⁻¹ * Real.log ((δ / d) ^ 2) + A =
          (2 * Real.pi)⁻¹ * Real.log (1 / d) - C₀ - 1 := by
      rw [Real.log_pow, Real.log_div hδ.ne' hd.ne', hδlog, Real.log_div one_ne_zero hd.ne',
        Real.log_one, zero_sub]
      field_simp
      ring
    calc
      _ ≤ (4 * Real.pi)⁻¹ * Real.log (lam⁻¹ / min (d ^ 2) lam⁻¹) + A := min_le_left _ _
      _ ≤ (4 * Real.pi)⁻¹ * Real.log ((δ / d) ^ 2) + A := by gcongr
      _ ≤ _ := by rw [hcalc]; linarith only [hw.log_le, hc₁]
  · have hδd : δ ≤ d := not_lt.mp h
    have hC : 0 < 2 * C₀ := by linarith
    have hCd : 2 * C₀ * B ≤ lam * δ ^ 2 :=
      (div_le_iff₀ (show 0 < δ ^ 2 by positivity)).1 (show 2 * C₀ * B / δ ^ 2 ≤ lam from le_max_right _ _)
    have hval : B / (lam * d ^ 2) ≤ c := by
      dsimp only [c]
      rw [← one_div, div_le_div_iff₀ (by positivity) hC, one_mul]
      rw [mul_comm B]
      exact hCd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hδd 2) hlam₀.le)
    have hv : C₀⁻¹ ≤ v⁻¹ := inv_anti₀ hw.v_pos hw.v_le
    have hc' : c + c = C₀⁻¹ := by dsimp only [c]; field_simp; norm_num
    calc
      _ ≤ B / (lam * d ^ 2) := min_le_right _ _
      _ ≤ c := hval
      _ ≤ _ := by rw [one_div]; linarith only [hc', hv]

end KPZ
