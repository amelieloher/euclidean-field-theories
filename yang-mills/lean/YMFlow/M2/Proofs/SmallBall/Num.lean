module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# SmallBall, helper: the real inequalities of "`β_m ≥ C̄`" in Lemma 7.6

The asymptotic inequalities in the variable `u = log β` (`ev_side`, `ev_small` copied from M1
`SmallFine/Grow.lean`; `ev_tau2`, `ev_tail` adapted from there), `δ = γ^{-1/2}(log γ)² ≤ τ`
(`delta_le_tau`, adapted from M1 `SmallFine/Tails.lean`), the value of the tail bound at `δ`, the bound
`γρ ≤ C x^{2D+4}` of the noise density (`Pb_bound`) and the final comparison (`final_real`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.SmallBall

open Filter Topology

/-- `x² ≤ c exp((log x)²)` for large `x`. -/
theorem ev_tau2 (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x ^ 2 ≤ c * Real.exp (Real.log x ^ 2) := by
  set M : ℝ := 3 + |Real.log c| with hM
  refine Filter.eventually_atTop.2 ⟨Real.exp M, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hu : M ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hM1 : 1 ≤ M := by have := abs_nonneg (Real.log c); linarith
  have hu1 : 1 ≤ Real.log x := hM1.trans hu
  have e1 : x ^ 2 = Real.exp (2 * Real.log x) := by
    rw [show 2 * Real.log x = Real.log x + Real.log x by ring, Real.exp_add, Real.exp_log hx0, sq]
  rw [e1, show c * Real.exp (Real.log x ^ 2) =
    Real.exp (Real.log c + Real.log x ^ 2) by rw [Real.exp_add, Real.exp_log hc]]
  refine Real.exp_le_exp.2 ?_
  have h1 : (3 + |Real.log c|) * Real.log x ≤ Real.log x ^ 2 := by nlinarith
  have h2 := neg_abs_le (Real.log c)
  nlinarith [abs_nonneg (Real.log c)]

/-- `K x^{4D} e^{Cx} e^{-c x⁴} ≤ 1/2` for large `x`. -/
theorem ev_tail (K₁ C c D : ℝ) (hc : 0 < c) (hK : 0 ≤ K₁) (hD : 0 ≤ D) :
    ∀ᶠ x : ℝ in atTop,
      K₁ * x ^ (4 * D) * Real.exp (C * x) * Real.exp (-(c * x ^ 4)) ≤ 1 / 2 := by
  set M : ℝ := K₁ + 4 * D + |C| + 1 with hM
  refine Filter.eventually_atTop.2 ⟨max 1 (M / c), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxM : M / c ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have h1 : x ^ (4 * D) ≤ Real.exp (4 * D * x) := by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.log_le_self hx0.le) (by linarith))
  have h2 : K₁ ≤ Real.exp K₁ := by linarith [Real.add_one_le_exp K₁]
  have h3 : K₁ * x ^ (4 * D) ≤ Real.exp (K₁ + 4 * D * x) := by
    rw [Real.exp_add]
    exact mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
  have hMc : M ≤ c * x := by rwa [div_le_iff₀ hc, mul_comm] at hxM
  have hx3 : x ≤ x ^ 3 := by
    have h2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
    have e : x ^ 3 = x * x ^ 2 := by ring
    rw [e]; nlinarith
  have h4 : M * x ≤ c * x ^ 4 := by
    have : c * x ≤ c * x ^ 3 := mul_le_mul_of_nonneg_left hx3 hc.le
    nlinarith
  have hCx : C * x ≤ |C| * x := mul_le_mul_of_nonneg_right (le_abs_self C) hx0.le
  have h5 : K₁ + 4 * D * x + C * x - c * x ^ 4 ≤ -1 := by nlinarith
  have h6 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp 1
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  calc K₁ * x ^ (4 * D) * Real.exp (C * x) * Real.exp (-(c * x ^ 4))
      ≤ Real.exp (K₁ + 4 * D * x) * Real.exp (C * x) * Real.exp (-(c * x ^ 4)) := by gcongr
    _ = Real.exp (K₁ + 4 * D * x + C * x - c * x ^ 4) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-1) := Real.exp_le_exp.2 h5
    _ ≤ 1 / 2 := h6

/-- `δ = γ^{-1/2} y² ≤ τ`, from `τ ≥ c γ^{-1/2} exp((log log γ)²)` (Definition d.admissible). -/
theorem delta_le_tau {γ y τ cK : ℝ} (hγ : 0 < γ) (hy : y = Real.log γ)
    (htau : y ^ 2 ≤ cK * Real.exp (Real.log y ^ 2))
    (hτ : cK ≤ τ * γ ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log γ) ^ 2))) :
    γ ^ (-(1 / 2 : ℝ)) * y ^ 2 ≤ τ := by
  rw [← hy] at hτ
  have h1 : cK * Real.exp (Real.log y ^ 2) ≤ τ * γ ^ (1 / 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_right hτ (Real.exp_pos (Real.log y ^ 2)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have h2 : 0 ≤ γ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hγ.le _
  calc γ ^ (-(1 / 2 : ℝ)) * y ^ 2 ≤ γ ^ (-(1 / 2 : ℝ)) * (τ * γ ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (htau.trans h1) h2
    _ = τ := by
        rw [mul_comm τ, ← mul_assoc, ← Real.rpow_add hγ]; norm_num

theorem rpow_neg_half_sq {γ : ℝ} (hγ : 0 < γ) : (γ ^ (-(1 / 2 : ℝ))) ^ 2 * γ = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_cancel₀ hγ.ne']

/-- The tail bound at `t = δ`: `γ^C exp(-c γ min(δ², τδ)) = exp(C y) exp(-c y⁴)`. -/
theorem tail_value {γ y CT cT τ δ : ℝ} (hγ : 0 < γ) (hy : y = Real.log γ)
    (hδ : δ = γ ^ (-(1 / 2 : ℝ)) * y ^ 2) (hδτ : δ ≤ τ) :
    γ ^ CT * Real.exp (-(cT * γ * min (δ ^ 2) (τ * δ))) =
      Real.exp (CT * y) * Real.exp (-(cT * y ^ 4)) := by
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hmin : min (δ ^ 2) (τ * δ) = δ ^ 2 := by
    rw [min_eq_left]
    nlinarith [mul_le_mul_of_nonneg_right hδτ hδ0]
  have hγδ : γ * δ ^ 2 = y ^ 4 := by
    rw [hδ, mul_pow, ← mul_assoc, mul_comm γ, rpow_neg_half_sq hγ]; ring
  rw [hmin, show cT * γ * δ ^ 2 = cT * (γ * δ ^ 2) by ring, hγδ, Real.rpow_def_of_pos hγ, ← hy,
    mul_comm y CT]

/-- The consequences of `ρ ≤ θ₀` with `θ₀ = min(c₁, r_e, r_L)/(2(k+1))`. -/
theorem theta_facts {c₁ re rL k ρ : ℝ} (hc : 0 < c₁) (hre : 0 < re) (hrL : 0 < rL) (hk : 0 ≤ k)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ min (min c₁ re) rL / (2 * (k + 1))) :
    (k + 1) * ρ < c₁ ∧ (k + 1) * ρ < rL ∧ ρ < re ∧ ρ < c₁ ∧ (k + 1) * ρ ≤ c₁ / 2 := by
  set μ := min (min c₁ re) rL with hμ
  have hμ0 : 0 < μ := lt_min (lt_min hc hre) hrL
  have h1 : (k + 1) * ρ ≤ μ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hρ
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; nlinarith
  have h2 : (k + 1) * ρ < μ := by linarith
  have h3 : ρ ≤ (k + 1) * ρ := by nlinarith
  have hμc : μ ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hμe : μ ≤ re := (min_le_left _ _).trans (min_le_right _ _)
  have hμL : μ ≤ rL := min_le_right _ _
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem rpow_two_mul {x D : ℝ} (hx : 0 < x) : (x ^ D) ^ 2 = x ^ (2 * D) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; ring_nf

theorem gamma_rho_sq {α γ x a ρ D : ℝ} (hα : 0 < α) (hγ2 : γ ≤ 2 * α)
    (ha : a ^ 2 = α) (hx : 1 ≤ x) (hD : 0 ≤ D) (hρ : ρ = a⁻¹ * (x ^ D + 1)) :
    γ * ρ ^ 2 ≤ 8 * (x ^ D) ^ 2 := by
  have hxD : 1 ≤ x ^ D := Real.one_le_rpow hx hD
  have e : γ * ρ ^ 2 = (γ / α) * (x ^ D + 1) ^ 2 := by
    rw [hρ, mul_pow, inv_pow, ha]; field_simp
  rw [e]
  have h1 : γ / α ≤ 2 := by rw [div_le_iff₀ hα]; linarith
  have h2 : (x ^ D + 1) ^ 2 ≤ 4 * (x ^ D) ^ 2 := by
    have : x ^ D + 1 ≤ 2 * x ^ D := by linarith
    exact (pow_le_pow_left₀ (by positivity) this 2).trans_eq (by ring)
  calc γ / α * (x ^ D + 1) ^ 2 ≤ 2 * (4 * (x ^ D) ^ 2) :=
        mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ = _ := by ring

theorem gamma_v_sq {γ x y n CG dt δ C₁ X : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 2 * x)
    (hn : 0 ≤ n) (hdt : dt ≤ C₁ * X) (hdt0 : 0 ≤ dt) (hδ : γ * δ ^ 2 = y ^ 4) :
    γ * (Real.sqrt n * (CG * dt * δ)) ^ 2 ≤ 16 * n * CG ^ 2 * C₁ ^ 2 * (X ^ 2 * x ^ 4) := by
  have e : γ * (Real.sqrt n * (CG * dt * δ)) ^ 2 = n * CG ^ 2 * dt ^ 2 * (γ * δ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hn]; ring
  rw [e, hδ]
  have h1 : dt ^ 2 ≤ C₁ ^ 2 * X ^ 2 :=
    (pow_le_pow_left₀ hdt0 hdt 2).trans_eq (by ring)
  have h2 : y ^ 4 ≤ 16 * x ^ 4 :=
    (pow_le_pow_left₀ hy0 hy 4).trans_eq (by ring)
  have h3 : 0 ≤ n * CG ^ 2 := by positivity
  calc n * CG ^ 2 * dt ^ 2 * y ^ 4 ≤ n * CG ^ 2 * (C₁ ^ 2 * X ^ 2) * (16 * x ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- **The noise density**: `γ(s + kρ + √N Cq)²/2 ≤ (8(1+k)² + 16 N CG² C₁²) x^{2D+4}`. -/
theorem Pb_bound {α γ x y a s ρ k n CG dt δ C₁ D : ℝ} (hα : 0 < α) (hγ2 : γ ≤ 2 * α)
    (hγ0 : 0 ≤ γ) (ha : a ^ 2 = α) (ha0 : 0 < a) (hx : 1 ≤ x) (hy0 : 0 ≤ y) (hy : y ≤ 2 * x)
    (hD : 0 ≤ D) (hρ : ρ = a⁻¹ * (x ^ D + 1)) (hs : s ≤ ρ) (hs0 : 0 ≤ s) (hk : 0 ≤ k)
    (hn : 0 ≤ n) (hdt : dt ≤ C₁ * x ^ D) (hdt0 : 0 ≤ dt) (hδ : γ * δ ^ 2 = y ^ 4) (hδ0 : 0 ≤ δ)
    (hCG : 0 ≤ CG) :
    γ * ((s + k * ρ + Real.sqrt n * (CG * dt * δ)) ^ 2 / 2) ≤
      (8 * (1 + k) ^ 2 + 16 * n * CG ^ 2 * C₁ ^ 2) * x ^ (2 * D + 4) := by
  have hx0 : 0 < x := by linarith
  have hT : x ^ (2 * D + 4) = (x ^ D) ^ 2 * x ^ 4 := by
    rw [rpow_two_mul hx0, Real.rpow_add hx0]; norm_cast
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hu : s + k * ρ ≤ (1 + k) * ρ := by linarith
  have hu0 : 0 ≤ s + k * ρ := by positivity
  have hv0 : 0 ≤ Real.sqrt n * (CG * dt * δ) := by positivity
  have hsq : ∀ u v : ℝ, (u + v) ^ 2 / 2 ≤ u ^ 2 + v ^ 2 := fun u v => by
    nlinarith [sq_nonneg (u - v)]
  have hA := gamma_rho_sq hα hγ2 ha hx hD hρ
  have hB := gamma_v_sq (CG := CG) hy0 hy hn hdt hdt0 hδ
  have hu2 : (s + k * ρ) ^ 2 ≤ (1 + k) ^ 2 * ρ ^ 2 :=
    (pow_le_pow_left₀ hu0 hu 2).trans_eq (by ring)
  have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx
  have hX4 : (x ^ D) ^ 2 ≤ (x ^ D) ^ 2 * x ^ 4 := le_mul_of_one_le_right (by positivity) hx4
  rw [hT]
  calc γ * ((s + k * ρ + Real.sqrt n * (CG * dt * δ)) ^ 2 / 2)
      ≤ γ * ((s + k * ρ) ^ 2 + (Real.sqrt n * (CG * dt * δ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsq _ _) hγ0
    _ = γ * (s + k * ρ) ^ 2 + γ * (Real.sqrt n * (CG * dt * δ)) ^ 2 := by ring
    _ ≤ (1 + k) ^ 2 * (γ * ρ ^ 2) + 16 * n * CG ^ 2 * C₁ ^ 2 * ((x ^ D) ^ 2 * x ^ 4) := by
        refine add_le_add ?_ hB
        calc γ * (s + k * ρ) ^ 2 ≤ γ * ((1 + k) ^ 2 * ρ ^ 2) := mul_le_mul_of_nonneg_left hu2 hγ0
          _ = _ := by ring
    _ ≤ (1 + k) ^ 2 * (8 * ((x ^ D) ^ 2 * x ^ 4)) +
          16 * n * CG ^ 2 * C₁ ^ 2 * ((x ^ D) ^ 2 * x ^ 4) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hA.trans ?_) (by positivity)) le_rfl
        exact mul_le_mul_of_nonneg_left hX4 (by norm_num)
    _ = _ := by ring

/-- **The final comparison**: `exp(-x^{6D+9}) ≤ exp(-Λ)^n / 2`. -/
theorem final_real {x D Λ C₆ : ℝ} {n : ℕ} (hx : 1 ≤ x) (hD : 0 ≤ D) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ C₆ * x ^ (2 * D + 4)) (hn : (n : ℝ) ≤ 64 * x ^ (4 * D))
    (hx5 : 64 * C₆ + 1 ≤ x ^ 5) :
    Real.exp (-(x ^ (6 * D + 9))) ≤ Real.exp (-Λ) ^ n / 2 := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < x ^ (2 * D + 4) := by positivity
  have hC6 : 0 ≤ C₆ := by
    by_contra h
    have h' : C₆ < 0 := lt_of_not_ge h
    have : C₆ * x ^ (2 * D + 4) < 0 := mul_neg_of_neg_of_pos h' hT0
    linarith
  have hS : x ^ (6 * D + 4) = x ^ (4 * D) * x ^ (2 * D + 4) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hS9 : x ^ (6 * D + 9) = x ^ (6 * D + 4) * x ^ 5 := by
    rw [show (6 * D + 9) = (6 * D + 4) + (5 : ℕ) by push_cast; ring, Real.rpow_add hx0,
      Real.rpow_natCast]
  have h1 : 1 ≤ x ^ (6 * D + 4) := Real.one_le_rpow hx (by linarith)
  have hnΛ : (n : ℝ) * Λ ≤ 64 * C₆ * x ^ (6 * D + 4) := by
    rw [hS]
    calc (n : ℝ) * Λ ≤ (64 * x ^ (4 * D)) * (C₆ * x ^ (2 * D + 4)) :=
          mul_le_mul hn hΛ hΛ0 (by positivity)
      _ = _ := by ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hkey : (n : ℝ) * Λ + Real.log 2 ≤ x ^ (6 * D + 9) := by
    rw [hS9]
    have : (64 * C₆ + 1) * x ^ (6 * D + 4) ≤ x ^ 5 * x ^ (6 * D + 4) :=
      mul_le_mul_of_nonneg_right hx5 (by positivity)
    nlinarith
  rw [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_log (show (0 : ℝ) < 2⁻¹ by norm_num),
    ← Real.exp_add, Real.log_inv]
  exact Real.exp_le_exp.2 (by linarith)

end YMFlow.M2.Proofs.SmallBall
