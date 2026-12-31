module

public import SigmaModel.Statements.Drift.Strength
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Uniform scale bounds for `DriftFiniteSide`

L2664–L2677 uses the positive length unit and a bound on the product
of the smooth-error amplitude, the inverse threshold and the length factors.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Filter

theorem stepH_ge {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L) (H : ℝ) (k : ℕ) :
    H ≤ stepH n L H k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hγ : 0 ≤ stiffGamma n L :=
    div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
  exact le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg k))

private theorem log_power_le (a : ℝ) : ∀ᶠ x : ℝ in atTop, Real.log x ^ a ≤ x := by
  have h := (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0 : ℝ) < 1)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx h₁
  simpa [Real.rpow_one, Real.norm_of_nonneg (zero_le_one.trans h₁),
    Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg h₁) _)] using hx

/-- The prefactor of the smooth tail is bounded uniformly in the remaining levels. -/
theorem smooth_scales (P D : ℝ) (hP : 0 ≤ P) :
    ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ {n L : ℕ} {H : ℝ}, 3 ≤ n → 1 ≤ L →
      H₀ ≤ H → ∀ k,
        4 ≤ stepM n L H k ∧ 0 < stepU n L H P k ∧
        (stepM n L H k : ℝ) ^ 6 * stepDelta n L H D k / stepU n L H P k ^ 2 ≤ 64 := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((log_power_le 12).and (log_power_le D))
  let H₀ := max (Real.exp 2) T
  have hE : 1 < Real.exp (2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  refine ⟨H₀, hE.trans_le (le_max_left _ _), ?_⟩
  intro n L H hn hL hH k
  let x := stepH n L H k
  have hx : H₀ ≤ x := hH.trans (stepH_ge hn hL H k)
  have hx₁ : 1 ≤ x := hE.le.trans ((le_max_left _ _).trans hx)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have hl : 2 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) ((le_max_left _ _).trans hx)
  have hp : 1 ≤ Real.log x ^ P := Real.one_le_rpow (by linarith) hP
  have hlogA := (hT x ((le_max_right _ _).trans hx)).1
  have hlogD := (hT x ((le_max_right _ _).trans hx)).2
  have hlarge : (4 : ℝ) ≤ Real.log x ^ 2 := by nlinarith
  have hM : (4 : ℝ) ≤ stepM n L H k := hlarge.trans (Nat.le_ceil _)
  have hu : 0 < stepU n L H P k := div_pos (zero_lt_one.trans_le hp) (Real.sqrt_pos.2 hx₀)
  refine ⟨by exact_mod_cast hM, hu, ?_⟩
  have hMle : (stepM n L H k : ℝ) ≤ 2 * Real.log x ^ 2 := by
    have hm := Nat.ceil_lt_add_one (show 0 ≤ Real.log x ^ 2 by positivity)
    change (stepM n L H k : ℝ) < _ at hm
    linarith
  have hM6 : (stepM n L H k : ℝ) ^ 6 ≤ 64 * x := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hlogA
    calc
      _ ≤ (2 * Real.log x ^ 2) ^ 6 := pow_le_pow_left₀ (by positivity) hMle _
      _ = 64 * Real.log x ^ 12 := by ring
      _ ≤ _ := by linarith
  have hu2 : x⁻¹ ≤ stepU n L H P k ^ 2 := by
    change x⁻¹ ≤ (Real.log x ^ P / √x) ^ 2
    rw [div_pow, Real.sq_sqrt hx₀.le, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hx₀.le
  have hd : 0 ≤ Real.log x ^ D := Real.rpow_nonneg (by linarith) _
  apply (div_le_iff₀ (pow_pos hu 2)).mpr
  calc
    _ = ((stepM n L H k : ℝ) ^ 6 * Real.log x ^ D) / x ^ 3 := by
      rw [show stepDelta n L H D k = Real.log x ^ D / x ^ 3 from rfl, mul_div_assoc]
    _ ≤ (64 * x * x) / x ^ 3 := by
      exact div_le_div_of_nonneg_right (mul_le_mul hM6 hlogD hd (by positivity)) (by positivity)
    _ = 64 * x⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hu2 (by norm_num)

/-- Reserve half of the exponential rate to absorb the polynomial factor. -/
theorem absorb_side_power {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (m : ℕ) :
    x ^ m * Real.exp (-a * x) ≤
      (m.factorial / (a / 2) ^ m) * Real.exp (-(a / 2) * x) := by
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have ha' : 0 < (a / 2) ^ m := pow_pos (half_pos ha) m
  have he := Real.pow_div_factorial_le_exp ((a / 2) * x) (by positivity) m
  rw [mul_pow, div_le_iff₀ hm] at he
  have hx' : x ^ m ≤ (m.factorial / (a / 2) ^ m) * Real.exp ((a / 2) * x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha']
    simpa only [mul_comm (x ^ m), mul_comm (m.factorial : ℝ)] using he
  calc
    _ ≤ (m.factorial / (a / 2) ^ m) * Real.exp ((a / 2) * x) * Real.exp (-a * x) :=
      mul_le_mul_of_nonneg_right hx' (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- An admitted side is large enough to absorb an extra strength factor in a spatial tail. -/
theorem strength_factor_absorbed {a : ℝ} (ha : 0 < a) :
    ∃ x₀ : ℝ, 1 < x₀ ∧ ∀ {x w : ℝ}, x₀ ≤ x → Real.log x ^ 2 ≤ w →
      x ≤ Real.exp (a * w) := by
  let t := max 1 a⁻¹
  refine ⟨Real.exp t, Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro x w hx hw
  have hx₀ : 0 < x := (Real.exp_pos t).trans_le hx
  have ht : t ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos t) hx
  have ht₁ : 1 ≤ Real.log x := (le_max_left _ _).trans ht
  have hta : a⁻¹ ≤ Real.log x := (le_max_right _ _).trans ht
  have h := mul_le_mul_of_nonneg_left hta ha.le
  rw [mul_inv_cancel₀ ha.ne'] at h
  have hs := mul_le_mul_of_nonneg_right h (show 0 ≤ Real.log x by linarith)
  rw [← Real.exp_log hx₀]
  apply Real.exp_le_exp.mpr
  exact (show Real.log x ≤ a * Real.log x ^ 2 by nlinarith only [hs]).trans
    (mul_le_mul_of_nonneg_left hw ha.le)

end SigmaModel.DriftFiniteSide
