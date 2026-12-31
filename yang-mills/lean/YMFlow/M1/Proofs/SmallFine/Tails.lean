module

public import YMFlow.M1.Proofs.SmallFine.Num

/-!
# SmallFine, helper: `θ ≤ τ` and the exponent of the plaquette tail (note:1509)
-/

@[expose] public section

namespace YMFlow.M1.SmallFine

/-- `θ = α^{-1/2} x^{D+2} ≤ τ`, from `τ ≥ c α^{-1/2} exp((log log α)²)` (Definition d.admissible). -/
theorem theta_le_tau {α x D τ cK : ℝ} (hα : 0 < α) (hx : x = Real.log α)
    (htau : x ^ (D + 2) ≤ cK * Real.exp (Real.log x ^ 2))
    (hτ : cK ≤ τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2))) :
    α ^ (-(1 / 2 : ℝ)) * x ^ (D + 2) ≤ τ := by
  rw [← hx] at hτ
  have h1 : cK * Real.exp (Real.log x ^ 2) ≤ τ * α ^ (1 / 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_right hτ (Real.exp_pos (Real.log x ^ 2)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have h2 : 0 ≤ α ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hα.le _
  calc α ^ (-(1 / 2 : ℝ)) * x ^ (D + 2) ≤ α ^ (-(1 / 2 : ℝ)) * (τ * α ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (htau.trans h1) h2
    _ = τ := by
        rw [mul_comm τ, ← mul_assoc, ← Real.rpow_add hα]; norm_num

/-- The exponent of the plaquette tail: `α^C exp(-c α min(θ², τθ)) = exp(C x) exp(-c x^{2D+4})`. -/
theorem tail_real {α x D CT cT τ θ : ℝ} (hα : 0 < α) (hx : x = Real.log α) (hx0 : 0 < x)
    (hθ : θ = α ^ (-(1 / 2 : ℝ)) * x ^ (D + 2)) (hθτ : θ ≤ τ) :
    α ^ CT * Real.exp (-(cT * α * min (θ ^ 2) (τ * θ))) =
      Real.exp (CT * x) * Real.exp (-(cT * x ^ (2 * D + 4))) := by
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hmin : min (θ ^ 2) (τ * θ) = θ ^ 2 := by
    rw [min_eq_left]
    nlinarith [mul_le_mul_of_nonneg_right hθτ hθ0]
  rw [hmin, show cT * α * θ ^ 2 = cT * (α * θ ^ 2) by ring, hθ, alpha_theta_sq hα hx0,
    Real.rpow_def_of_pos hα, ← hx, mul_comm x CT]

/-- The sum of the plaquette and noise bounds, as a real inequality. -/
theorem real_total {x D CT cT E Cd nP nE : ℝ} {n : ℕ} (hx : 0 ≤ x) (hE : 0 ≤ E)
    (hT : 0 ≤ x ^ (2 * D + 4))
    (hP : nP ≤ 16 * Cd ^ 4 * x ^ (4 * D)) (hQ : nE ≤ 4 * x ^ (4 * D)) :
    nP * (Real.exp (CT * x) * Real.exp (-(cT * x ^ (2 * D + 4)))) +
        nE * (E * Real.exp (x / 2) ^ n * Real.exp (-(x ^ (2 * D + 4) / 2))) ≤
      (16 * Cd ^ 4 + 4 * E) * x ^ (4 * D) * Real.exp (max CT ((n : ℝ) / 2) * x) *
        Real.exp (-(min cT (1 / 2) * x ^ (2 * D + 4))) := by
  set T := x ^ (2 * D + 4) with hTdef
  set X := x ^ (4 * D) with hXdef
  have ha : Real.exp (CT * x) * Real.exp (-(cT * T)) ≤
      Real.exp (max CT ((n : ℝ) / 2) * x) * Real.exp (-(min cT (1 / 2) * T)) := by
    refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_right (min_le_left cT (1 / 2)) hT
    linarith
  have hb : E * Real.exp (x / 2) ^ n * Real.exp (-(T / 2)) ≤
      E * (Real.exp (max CT ((n : ℝ) / 2) * x) * Real.exp (-(min cT (1 / 2) * T))) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hE
    refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
    · rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : (n : ℝ) / 2 ≤ max CT ((n : ℝ) / 2) := le_max_right _ _
      nlinarith
    · have := mul_le_mul_of_nonneg_right (min_le_right cT (1 / 2)) hT
      linarith
  set M := Real.exp (max CT ((n : ℝ) / 2) * x) * Real.exp (-(min cT (1 / 2) * T)) with hM
  have hM0 : 0 ≤ M := by positivity
  have ha0 : 0 ≤ Real.exp (CT * x) * Real.exp (-(cT * T)) := by positivity
  have hb0 : 0 ≤ E * Real.exp (x / 2) ^ n * Real.exp (-(T / 2)) := by positivity
  calc _ ≤ (16 * Cd ^ 4 * X) * M + (4 * X) * (E * M) :=
        add_le_add (mul_le_mul hP ha ha0 (by positivity)) (mul_le_mul hQ hb hb0 (by positivity))
    _ = _ := by ring

end YMFlow.M1.SmallFine
