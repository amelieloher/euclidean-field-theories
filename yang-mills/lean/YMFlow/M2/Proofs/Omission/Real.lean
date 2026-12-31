module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# Real inequalities for x.omission

Elementary bounds of polynomials against exponentials. `cubic_le` is M1 `real_R2` (Sbar/Real.lean)
with `2 + v` replaced by any `w > 0`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Omission

/-- `(1+s)^p e^{-as}` is bounded for `s ≥ 0`. -/
theorem polyExp_bound {p a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 0 ≤ s → (1 + s) ^ p * Real.exp (-(a * s)) ≤ M := by
  set n := ⌈p⌉₊
  set B := max 1 (1 / a)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBa : 1 ≤ B * a := by
    have : 1 / a ≤ B := le_max_right _ _
    rwa [div_le_iff₀ ha] at this
  refine ⟨B ^ n * (n.factorial : ℝ) * Real.exp 1, by positivity, fun s hs => ?_⟩
  have h1 : (1 + s) ^ p ≤ (1 + s) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil p)
  have h2 : 1 + s ≤ B * (1 + a * s) := by nlinarith
  have h3 : (1 + s) ^ n ≤ B ^ n * (1 + a * s) ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h2 n
  have h4 : (1 + a * s) ^ n ≤ (n.factorial : ℝ) * Real.exp (1 + a * s) := by
    have := Real.pow_div_factorial_le_exp (x := 1 + a * s) (by positivity) n
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h5 : Real.exp (1 + a * s) * Real.exp (-(a * s)) = Real.exp 1 := by
    rw [← Real.exp_add]; ring_nf
  have he : 0 ≤ Real.exp (-(a * s)) := (Real.exp_pos _).le
  calc (1 + s) ^ p * Real.exp (-(a * s))
      ≤ (B ^ n * ((n.factorial : ℝ) * Real.exp (1 + a * s))) * Real.exp (-(a * s)) := by
        gcongr
        exact h1.trans (h3.trans (by gcongr))
    _ = B ^ n * (n.factorial : ℝ) * (Real.exp (1 + a * s) * Real.exp (-(a * s))) := by ring
    _ = _ := by rw [h5]

/-- `w u - c u³` is bounded above for `u ≥ 0` (M1 `real_R2`). -/
theorem cubic_le {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (u : ℝ) (hu : 0 ≤ u) :
    w * u - c * u ^ 3 ≤ w * max 1 (w / c) := by
  set u0 := max 1 (w / c) with hu0
  have h1 : 1 ≤ u0 := le_max_left _ _
  have h2 : w ≤ c * u0 := by
    have : w / c ≤ u0 := le_max_right _ _
    rwa [div_le_iff₀ hc, mul_comm] at this
  by_cases h : u ≤ u0
  · nlinarith [pow_nonneg hu 3, mul_nonneg hc.le (pow_nonneg hu 3)]
  · push Not at h
    have h3 : w ≤ c * u := by nlinarith
    nlinarith [mul_nonneg hu hu, mul_nonneg hc.le (mul_nonneg hu hu)]

/-- `α^a (log α)^q e^{-c' (log α)³} ≤ C α^{-u}` for `α ≥ 3`, `a ≤ 2`, `q ≤ n`. -/
theorem omit_real {c' u a q : ℝ} (hc : 0 < c') (hu : 0 ≤ u) (n : ℕ) (ha : a ≤ 2)
    (hq : q ≤ n) {α : ℝ} (hα : 3 ≤ α) :
    α ^ a * Real.log α ^ q * Real.exp (-(c' * Real.log α ^ 3)) ≤
      (n.factorial : ℝ) * Real.exp ((3 + u) * max 1 ((3 + u) / c')) * α ^ (-u) := by
  have hα0 : 0 < α := by linarith
  set L := Real.log α with hL
  have hL1 : 1 ≤ L := Lib.Gaussian.one_le_log hα
  have e1 : α ^ a ≤ Real.exp (2 * L) := by
    rw [Real.rpow_def_of_pos hα0]
    exact Real.exp_le_exp.2 (by nlinarith)
  have e2 : α ^ (-u) = Real.exp (-u * L) := by
    rw [Real.rpow_def_of_pos hα0]; congr 1; rw [hL]; ring
  have e3 : L ^ q ≤ (n.factorial : ℝ) * Real.exp L := by
    have h1 : L ^ q ≤ L ^ n := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 hq
    have h2 := Real.pow_div_factorial_le_exp (x := L) (by linarith) n
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hR := cubic_le hc (by linarith : (0 : ℝ) < 3 + u) L (by linarith)
  rw [e2]
  calc α ^ a * L ^ q * Real.exp (-(c' * L ^ 3))
      ≤ Real.exp (2 * L) * ((n.factorial : ℝ) * Real.exp L) * Real.exp (-(c' * L ^ 3)) := by
        gcongr
    _ = (n.factorial : ℝ) * Real.exp (3 * L - c' * L ^ 3) := by
        rw [mul_comm (Real.exp (2 * L)), mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ (n.factorial : ℝ) * Real.exp ((3 + u) * max 1 ((3 + u) / c') + -u * L) := by
        gcongr
        nlinarith
    _ = _ := by rw [Real.exp_add]; ring

/-- From the side bound of M1 Side: `10 k (log α)⁵ ≤ S` for `k = min 1 (e^{-s₀/κ}/(1200 (2κ)⁵))`. -/
theorem side_real {κ s0 α S : ℝ} (hκ : 0 < κ) (hα : 3 ≤ α)
    (hS : Real.exp ((α / 2 - s0) / κ) ≤ S) :
    10 * min 1 (Real.exp (-s0 / κ) / (1200 * (2 * κ) ^ 5)) * Real.log α ^ 5 ≤ S := by
  have hα0 : 0 < α := by linarith
  have hL0 : 0 ≤ Real.log α := Real.log_nonneg (by linarith)
  have hLα : Real.log α ≤ α := Real.log_le_self hα0.le
  set E0 := Real.exp (-s0 / κ)
  have hE0 : 0 < E0 := Real.exp_pos _
  have h1 : Real.exp ((α / 2 - s0) / κ) = E0 * Real.exp (α / (2 * κ)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have h2 := Real.pow_div_factorial_le_exp (x := α / (2 * κ)) (by positivity) 5
  have h3 : (α / (2 * κ)) ^ 5 / (Nat.factorial 5 : ℝ) = α ^ 5 / (120 * (2 * κ) ^ 5) := by
    rw [div_pow]; simp [Nat.factorial]; field_simp
  rw [h3] at h2
  have h4 : Real.log α ^ 5 ≤ α ^ 5 := pow_le_pow_left₀ hL0 hLα 5
  have h5 : 10 * min 1 (E0 / (1200 * (2 * κ) ^ 5)) * Real.log α ^ 5 ≤
      10 * (E0 / (1200 * (2 * κ) ^ 5)) * Real.log α ^ 5 := by
    gcongr; exact min_le_right _ _
  have h6 : 10 * (E0 / (1200 * (2 * κ) ^ 5)) * Real.log α ^ 5 ≤
      E0 * (α ^ 5 / (120 * (2 * κ) ^ 5)) := by
    have : 10 * (E0 / (1200 * (2 * κ) ^ 5)) * Real.log α ^ 5 =
        E0 * (Real.log α ^ 5 / (120 * (2 * κ) ^ 5)) := by field_simp; ring
    rw [this]; gcongr
  have h7 : E0 * (α ^ 5 / (120 * (2 * κ) ^ 5)) ≤ E0 * Real.exp (α / (2 * κ)) := by gcongr
  linarith

end YMFlow.M2.Proofs.Omission
