module

public import YMFlow.M1.Proofs.Backstep.Asym

/-!
# Backstep, helper: the conditions on `x = log β_M` (Step 7 of the note)

For `x` large: `e^x` exceeds the thresholds, `2x^{27} < (e^x/2)^{1/2}`, `4x^{33} ≤ c_W (e^x/2)^{1/2}`,
`3x ≤ c x⁴`, `x ≤ νx⁶/2`, the side condition, and `K x^{165} ≤ e^{ε₁x}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open Filter

theorem ev_sqrt_gt (k : ℕ) (a : ℝ) :
    ∀ᶠ x : ℝ in atTop, a * x ^ k ≤ Real.sqrt (Real.exp x / 2) := by
  filter_upwards [ev_poly_exp (2 * k) (2 * a ^ 2) one_pos, eventually_ge_atTop 0] with x hx hx0
  by_cases ha : a * x ^ k ≤ 0
  · exact ha.trans (Real.sqrt_nonneg _)
  · push Not at ha
    rw [Real.le_sqrt' ha]
    rw [one_mul] at hx
    have : (a * x ^ k) ^ 2 = a ^ 2 * x ^ (2 * k) := by ring
    rw [this]
    linarith

theorem asym_ev (T₀ cW cB ν cF cD b Kt ε₁ : ℝ) (hcW : 0 < cW) (hcB : 0 < cB) (hν : 0 < ν)
    (hε₁ : 0 < ε₁) : ∃ X : ℝ, 10 ≤ X ∧ ∀ x ≥ X,
      T₀ ≤ Real.exp x ∧ 2 * x ^ 27 < Real.sqrt (Real.exp x / 2) ∧
      4 * x ^ 33 ≤ cW * Real.sqrt (Real.exp x / 2) ∧ 3 * x ≤ cB * x ^ 4 ∧ x ≤ ν * x ^ 6 / 2 ∧
      (2 / cD) * (2 + 6 * b + 1 / cF) * x ^ 6 ≤ Real.exp x ∧
      Kt * x ^ 165 ≤ Real.exp (ε₁ * x) := by
  have h1 := Real.tendsto_exp_atTop.eventually (eventually_ge_atTop T₀)
  have h2 := ev_sqrt_gt 27 3
  have h3 := ev_sqrt_gt 33 (5 / cW)
  have h4 := ev_le_pow (k := 3) (by norm_num) (3 / cB)
  have h5 := ev_le_pow (k := 5) (by norm_num) (2 / ν)
  have h6 := ev_poly_exp 6 ((2 / cD) * (2 + 6 * b + 1 / cF)) one_pos
  have h7 := ev_poly_exp 165 Kt hε₁
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and
    (h7.and (eventually_ge_atTop 10))))))))
  refine ⟨max X 10, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hX x (le_of_max_le_left hx)
  have hx0 : 0 < x := by linarith
  have hp27 : 0 < x ^ 27 := by positivity
  have hp33 : 0 < x ^ 33 := by positivity
  refine ⟨e1, by linarith, ?_, ?_, ?_, by simpa using e6, e7⟩
  · have : 4 * x ^ 33 ≤ cW * (5 / cW * x ^ 33) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hcW.ne']; linarith
    exact this.trans (by gcongr)
  · have : 3 / cB * x ≤ x ^ 3 * x := by gcongr
    have h : 3 * x = cB * (3 / cB * x) := by field_simp
    rw [h, show x ^ 4 = x ^ 3 * x by ring]
    gcongr
  · have : 2 / ν * x ≤ x ^ 5 * x := by gcongr
    have h : ν * (2 / ν * x) / 2 = x := by field_simp
    calc x = ν * (2 / ν * x) / 2 := h.symm
      _ ≤ ν * (x ^ 5 * x) / 2 := by gcongr
      _ = ν * x ^ 6 / 2 := by ring

end YMFlow.M1.Backstep
