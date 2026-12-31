module

public import YMFlow.Lib.Laplace.Laplace01

/-!
# BackstepM, helper: the numbers of Step 2

With `x = β_m`, `L = log x`, `R = ⌈L^6⌉`, `r₀ = 2L^{27}` (the bound `2(log β_{m'})^{2D+7}`, `D = 10`, of the
fine field where `χ ≠ 0`, with `β_{m'} ≤ β_m`) and `0 < s ≤ √2 x^{-1/2}` (`s = β_{m'}^{-1/2}`,
`β_{m'} ≥ β_m/2`): for large `x`, `s ≤ c/(R r₀)` (the condition of l.treepoly (ii)), and the error
`C((R r₀)^a s^{n+1} + r₀^b e^{-νR/2})` of l.treepoly (ii) is at most `x^{-(n+1)/2+ε}` ((e.ptof), 12:158-160:
"because `e^{-νR/2}` is smaller than every power of `β_m^{-1}`").
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open Filter Real

/-- `g ≤ x^δ` eventually for `g` a constant times a power of `log x`. -/
theorem ev_const_logpow_le (K : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x ^ k ≤ x ^ δ := by
  have h := (YMFlow.Lib.Laplace.SubPow.const K).mul (YMFlow.Lib.Laplace.SubPow.logpow (k : ℝ)) δ hδ
  filter_upwards [h, eventually_gt_atTop 1] with x hx h1
  have hL : 0 ≤ Real.log x := Real.log_nonneg h1.le
  rw [Real.rpow_natCast] at hx
  exact (le_abs_self _).trans hx

theorem rpow_half_pow {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x ^ (-(1 / 2 : ℝ))) ^ (n + 1) = x ^ (-((n : ℝ) + 1) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 1
  push_cast
  ring

/-- **The numbers of Step 2.** -/
theorem step2_num {c : ℝ} (hc : 0 < c) (C : ℝ) {ν ε₁ : ℝ} (hν : 0 < ν) (hε : 0 < ε₁) (a b n : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ s : ℝ, 0 < s → s ≤ Real.sqrt 2 * x ^ (-(1 / 2 : ℝ)) →
      (1 : ℝ) ≤ (⌈Real.log x ^ 6⌉₊ : ℝ) ∧ 1 ≤ 2 * Real.log x ^ 27 ∧
      s ≤ c / ((⌈Real.log x ^ 6⌉₊ : ℝ) * (2 * Real.log x ^ 27)) ∧
      C * ((((⌈Real.log x ^ 6⌉₊ : ℝ) * (2 * Real.log x ^ 27)) ^ a * s ^ (n + 1) +
        (2 * Real.log x ^ 27) ^ b * Real.exp (-(ν * (⌈Real.log x ^ 6⌉₊ : ℝ) / 2)))) ≤
      x ^ (-((n : ℝ) + 1) / 2 + ε₁) := by
  set M : ℝ := ((n : ℝ) + 1) / 2 + 1 with hM
  have hL5 : ∀ᶠ x : ℝ in atTop, 2 * M / ν ≤ Real.log x := by
    exact Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hL1 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hL1, hL5, eventually_gt_atTop 0,
    ev_const_logpow_le (4 * Real.sqrt 2 / c) 33 (by norm_num : (0 : ℝ) < 1 / 2),
    ev_const_logpow_le (2 * |C| * 4 ^ a * Real.sqrt 2 ^ (n + 1)) (33 * a) hε,
    ev_const_logpow_le (2 * |C| * 2 ^ b) (27 * b) one_pos] with x hL hL5 hx h1 h2 h3
  intro s hs0 hs
  rw [Real.rpow_one] at h3
  set L := Real.log x with hLdef
  set R : ℝ := (⌈L ^ 6⌉₊ : ℝ) with hR
  have hL0 : 0 ≤ L := by linarith
  have hL6 : 1 ≤ L ^ 6 := one_le_pow₀ hL
  have hR1 : L ^ 6 ≤ R := Nat.le_ceil _
  have hR2 : R ≤ 2 * L ^ 6 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L ^ 6 by positivity)
    linarith
  have hr1 : 1 ≤ 2 * L ^ 27 := by nlinarith [one_le_pow₀ (n := 27) hL]
  have hRr : R * (2 * L ^ 27) ≤ 4 * L ^ 33 := by
    calc R * (2 * L ^ 27) ≤ 2 * L ^ 6 * (2 * L ^ 27) := by gcongr
      _ = 4 * L ^ 33 := by ring
  have hRr0 : 0 < R * (2 * L ^ 27) := by positivity
  have hxh : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx _
  have hsq : 0 < Real.sqrt 2 := by positivity
  refine ⟨hL6.trans hR1, hr1, ?_, ?_⟩
  · -- `s ≤ c/(R r₀)`
    rw [le_div_iff₀ hRr0]
    have hxx : x ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hx]; norm_num
    calc s * (R * (2 * L ^ 27)) ≤ Real.sqrt 2 * x ^ (-(1 / 2 : ℝ)) * (4 * L ^ 33) := by gcongr
      _ = c * (x ^ (-(1 / 2 : ℝ)) * (4 * Real.sqrt 2 / c * L ^ 33)) := by field_simp
      _ ≤ c * (x ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ)) := by gcongr
      _ = c := by rw [hxx, mul_one]
  · -- the error
    have hp : 0 < x ^ (-((n : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hx _
    have hsplit : x ^ (-((n : ℝ) + 1) / 2 + ε₁) = x ^ (-((n : ℝ) + 1) / 2) * x ^ ε₁ :=
      Real.rpow_add hx _ _
    -- first term
    have hs' : s ^ (n + 1) ≤ Real.sqrt 2 ^ (n + 1) * x ^ (-((n : ℝ) + 1) / 2) := by
      rw [← rpow_half_pow hx, ← mul_pow]
      exact pow_le_pow_left₀ hs0.le hs _
    have hT1 : |C| * ((R * (2 * L ^ 27)) ^ a * s ^ (n + 1)) ≤
        x ^ (-((n : ℝ) + 1) / 2) * x ^ ε₁ / 2 := by
      calc |C| * ((R * (2 * L ^ 27)) ^ a * s ^ (n + 1))
          ≤ |C| * ((4 * L ^ 33) ^ a * (Real.sqrt 2 ^ (n + 1) * x ^ (-((n : ℝ) + 1) / 2))) := by
            gcongr
        _ = x ^ (-((n : ℝ) + 1) / 2) *
            (2 * |C| * 4 ^ a * Real.sqrt 2 ^ (n + 1) * L ^ (33 * a)) / 2 := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ x ^ (-((n : ℝ) + 1) / 2) * x ^ ε₁ / 2 := by gcongr
    -- second term
    have hexp : Real.exp (-(ν * R / 2)) ≤ x ^ (-M) := by
      rw [Real.rpow_def_of_pos hx, ← hLdef]
      refine Real.exp_le_exp.2 ?_
      have h5 : M * 2 / ν ≤ L ^ 5 := by
        calc M * 2 / ν = 2 * M / ν := by ring
          _ ≤ L := hL5
          _ ≤ L ^ 5 := le_self_pow₀ hL (by norm_num)
      have h5' : M * 2 ≤ ν * L ^ 5 := by rw [div_le_iff₀ hν] at h5; linarith
      have : L * M * 2 ≤ ν * R := by
        calc L * M * 2 = L * (M * 2) := by ring
          _ ≤ L * (ν * L ^ 5) := by gcongr
          _ = ν * L ^ 6 := by ring
          _ ≤ ν * R := by gcongr
      linarith
    have hxM : x ^ (-M) * x = x ^ (-((n : ℝ) + 1) / 2) := by
      rw [← Real.rpow_add_one hx.ne', hM]; congr 1; ring
    have hx1 : 1 ≤ x := by
      by_contra h
      have := Real.log_nonpos hx.le (not_le.1 h).le
      linarith
    have hxe : 1 ≤ x ^ ε₁ := Real.one_le_rpow hx1 hε.le
    have hT2 : |C| * ((2 * L ^ 27) ^ b * Real.exp (-(ν * R / 2))) ≤
        x ^ (-((n : ℝ) + 1) / 2) * x ^ ε₁ / 2 := by
      calc |C| * ((2 * L ^ 27) ^ b * Real.exp (-(ν * R / 2)))
          ≤ |C| * ((2 * L ^ 27) ^ b * x ^ (-M)) := by gcongr
        _ = x ^ (-M) * (2 * |C| * 2 ^ b * L ^ (27 * b)) / 2 := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ x ^ (-M) * x / 2 := by gcongr
        _ = x ^ (-((n : ℝ) + 1) / 2) * 1 / 2 := by rw [hxM, mul_one]
        _ ≤ x ^ (-((n : ℝ) + 1) / 2) * x ^ ε₁ / 2 := by gcongr
    rw [hsplit]
    calc C * ((R * (2 * L ^ 27)) ^ a * s ^ (n + 1) + (2 * L ^ 27) ^ b * Real.exp (-(ν * R / 2)))
        ≤ |C| * ((R * (2 * L ^ 27)) ^ a * s ^ (n + 1) +
            (2 * L ^ 27) ^ b * Real.exp (-(ν * R / 2))) := by
          refine mul_le_mul_of_nonneg_right (le_abs_self C) ?_
          positivity
      _ = |C| * ((R * (2 * L ^ 27)) ^ a * s ^ (n + 1)) +
            |C| * ((2 * L ^ 27) ^ b * Real.exp (-(ν * R / 2))) := by ring
      _ ≤ _ := by linarith

end YMFlow.M2.Proofs.BackstepM
