module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# LocalFn, helper: the elementary asymptotics of the conclusion of the note
-/

@[expose] public section

namespace YMFlow.M1.LocalFn

theorem log_pow_le (a : ℕ) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ a ≤ (δ⁻¹) ^ a * x ^ ((a : ℝ) * δ) := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ
  calc Real.log x ^ a ≤ (x ^ δ / δ) ^ a := pow_le_pow_left₀ h0 h1 a
    _ = (δ⁻¹) ^ a * x ^ ((a : ℝ) * δ) := by
        have h2 : (x ^ δ) ^ a = x ^ ((a : ℝ) * δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm]
        rw [div_eq_inv_mul, mul_pow, h2]

theorem rpow_neg_mono {b : ℝ} (hb : 1 ≤ b) {y z : ℝ} (h : y ≤ z) : b ^ y ≤ b ^ z :=
  Real.rpow_le_rpow_of_exponent_le hb h

theorem asym1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b →
    (Real.sqrt b)⁻¹ * Real.log b ^ 45 ≤ C * b ^ (-(1 / 3 : ℝ)) := by
  refine ⟨((1 / 270 : ℝ)⁻¹) ^ 45, by positivity, fun b hb => ?_⟩
  have hb0 : 0 < b := by linarith
  have h1 := log_pow_le 45 (δ := 1 / 270) (by norm_num) hb
  have h2 : (Real.sqrt b)⁻¹ = b ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hb0.le]
  rw [h2]
  calc b ^ (-(1 / 2 : ℝ)) * Real.log b ^ 45
      ≤ b ^ (-(1 / 2 : ℝ)) * (((1 / 270 : ℝ)⁻¹) ^ 45 * b ^ (((45 : ℕ) : ℝ) * (1 / 270))) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hb0.le _)
    _ = ((1 / 270 : ℝ)⁻¹) ^ 45 * b ^ (-(1 / 3 : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_add hb0]
        congr 2
        norm_num

theorem asym2 {c : ℝ} (hc : 0 < c) : ∃ B0 : ℝ, 1 ≤ B0 ∧ ∀ b : ℝ, B0 ≤ b →
    b ^ 2 * Real.exp (-(c * Real.log b ^ 4)) ≤ b ^ (-(1 / 3 : ℝ)) := by
  refine ⟨Real.exp (max 1 (3 / c)), Real.one_le_exp (le_trans (by norm_num) (le_max_left _ _)),
    fun b hb => ?_⟩
  have hb0 : 0 < b := lt_of_lt_of_le (Real.exp_pos _) hb
  have hb1 : 1 ≤ b := le_trans (Real.one_le_exp (le_trans (by norm_num) (le_max_left _ _))) hb
  have hL : max 1 (3 / c) ≤ Real.log b := by
    rw [← Real.exp_le_exp, Real.exp_log hb0]; exact hb
  have hL1 : 1 ≤ Real.log b := le_trans (le_max_left _ _) hL
  have hL3 : 3 / c ≤ Real.log b := le_trans (le_max_right _ _) hL
  have h4 : 3 * Real.log b ≤ c * Real.log b ^ 4 := by
    have h3 : 3 ≤ c * Real.log b := by
      rw [div_le_iff₀ hc] at hL3; linarith
    have : Real.log b ≤ Real.log b ^ 3 := by nlinarith [hL1, sq_nonneg (Real.log b)]
    nlinarith
  have h5 : Real.exp (-(c * Real.log b ^ 4)) ≤ b⁻¹ ^ 3 := by
    calc Real.exp (-(c * Real.log b ^ 4)) ≤ Real.exp (-(3 * Real.log b)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = b⁻¹ ^ 3 := by
          have h6 : Real.exp (3 * Real.log b) = b ^ 3 := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hb0]
          rw [Real.exp_neg, h6, inv_pow]
  calc b ^ 2 * Real.exp (-(c * Real.log b ^ 4)) ≤ b ^ 2 * b⁻¹ ^ 3 :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = b ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one]
        field_simp
    _ ≤ b ^ (-(1 / 3 : ℝ)) := rpow_neg_mono hb1 (by norm_num)

theorem asym3 {ε cs : ℝ} (hε : 0 < ε) (hcs : 0 < cs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b β ι : ℝ, 1 ≤ b → b ≤ β → ε * β ≤ b → ι ≤ cs⁻¹ * Real.log β + 1 →
      0 ≤ ι → ι * b ^ (-(5 / 12 : ℝ)) ≤ C * b ^ (-(1 / 3 : ℝ)) := by
  refine ⟨cs⁻¹ * 12 + (cs⁻¹ * |Real.log ε| + 1), by positivity, fun b β ι hb hbβ hεβ hι hι0 => ?_⟩
  have hb0 : 0 < b := by linarith
  have hβ0 : 0 < β := by linarith
  have h1 : Real.log β ≤ Real.log b - Real.log ε := by
    have : β ≤ b / ε := by rw [le_div_iff₀ hε]; linarith
    calc Real.log β ≤ Real.log (b / ε) := Real.log_le_log hβ0 this
      _ = Real.log b - Real.log ε := Real.log_div hb0.ne' hε.ne'
  have h2 : Real.log b ≤ 12 * b ^ (1 / 12 : ℝ) := by
    have := Real.log_le_rpow_div hb0.le (show (0 : ℝ) < 1 / 12 by norm_num)
    have h12 : (1 / 12 : ℝ)⁻¹ = 12 := by norm_num
    rw [div_eq_mul_inv, h12] at this
    linarith
  have hL0 : 0 ≤ Real.log b := Real.log_nonneg hb
  have h3 : ι ≤ cs⁻¹ * (12 * b ^ (1 / 12 : ℝ)) + (cs⁻¹ * |Real.log ε| + 1) := by
    have : cs⁻¹ * Real.log β ≤ cs⁻¹ * (12 * b ^ (1 / 12 : ℝ)) + cs⁻¹ * |Real.log ε| := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hcs.le)
      have := neg_le_abs (Real.log ε)
      linarith
    linarith
  have hbp : 0 < b ^ (-(5 / 12 : ℝ)) := Real.rpow_pos_of_pos hb0 _
  have h4 : b ^ (1 / 12 : ℝ) * b ^ (-(5 / 12 : ℝ)) = b ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hb0]; norm_num
  have h5 : b ^ (-(5 / 12 : ℝ)) ≤ b ^ (-(1 / 3 : ℝ)) := rpow_neg_mono hb (by norm_num)
  calc ι * b ^ (-(5 / 12 : ℝ)) ≤ (cs⁻¹ * (12 * b ^ (1 / 12 : ℝ)) + (cs⁻¹ * |Real.log ε| + 1)) *
        b ^ (-(5 / 12 : ℝ)) := mul_le_mul_of_nonneg_right h3 hbp.le
    _ = cs⁻¹ * 12 * (b ^ (1 / 12 : ℝ) * b ^ (-(5 / 12 : ℝ))) +
        (cs⁻¹ * |Real.log ε| + 1) * b ^ (-(5 / 12 : ℝ)) := by ring
    _ ≤ cs⁻¹ * 12 * b ^ (-(1 / 3 : ℝ)) + (cs⁻¹ * |Real.log ε| + 1) * b ^ (-(1 / 3 : ℝ)) := by
        rw [h4]
        gcongr
    _ = _ := by ring

theorem asym4 {cs : ℝ} (hcs : 0 < cs) (a : ℕ) (ha : a ≤ 36) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b β ι : ℝ, 1 ≤ b → b ≤ β → cs⁻¹ * Real.log β ≤ ι →
      Real.exp (-(cs * ι)) * Real.log b ^ a ≤ C * b ^ (-(1 / 3 : ℝ)) := by
  refine ⟨((1 / 108 : ℝ)⁻¹) ^ a, by positivity, fun b β ι hb hbβ hι => ?_⟩
  have hb0 : 0 < b := by linarith
  have hβ0 : 0 < β := by linarith
  have h1 : Real.exp (-(cs * ι)) ≤ b⁻¹ := by
    have : Real.log β ≤ cs * ι := by
      have := mul_le_mul_of_nonneg_left hι hcs.le
      rwa [← mul_assoc, mul_inv_cancel₀ hcs.ne', one_mul] at this
    calc Real.exp (-(cs * ι)) ≤ Real.exp (-Real.log β) := Real.exp_le_exp.2 (by linarith)
      _ = β⁻¹ := by rw [Real.exp_neg, Real.exp_log hβ0]
      _ ≤ b⁻¹ := inv_anti₀ hb0 hbβ
  have h2 := log_pow_le a (δ := 1 / 108) (by norm_num) hb
  have h3 : b ^ ((a : ℝ) * (1 / 108)) ≤ b ^ (1 / 3 : ℝ) :=
    rpow_neg_mono hb (by
      have : (a : ℝ) ≤ 36 := by exact_mod_cast ha
      linarith)
  have hL : 0 ≤ Real.log b ^ a := pow_nonneg (Real.log_nonneg hb) a
  calc Real.exp (-(cs * ι)) * Real.log b ^ a ≤ b⁻¹ * (((1 / 108 : ℝ)⁻¹) ^ a * b ^ ((a : ℝ) * (1 / 108))) :=
        mul_le_mul h1 h2 hL (inv_nonneg.2 hb0.le)
    _ ≤ b⁻¹ * (((1 / 108 : ℝ)⁻¹) ^ a * b ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
    _ = ((1 / 108 : ℝ)⁻¹) ^ a * (b ^ (-(1 : ℝ)) * b ^ (1 / 3 : ℝ)) := by
        rw [Real.rpow_neg_one]; ring
    _ = ((1 / 108 : ℝ)⁻¹) ^ a * b ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_add hb0]; norm_num
    _ ≤ ((1 / 108 : ℝ)⁻¹) ^ a * b ^ (-(1 / 3 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (rpow_neg_mono hb (by norm_num)) (by positivity)

theorem asym5 {t : ℝ} (ht : 0 < t) : ∃ B : ℝ, 1 ≤ B ∧ ∀ b : ℝ, B ≤ b → b ^ (-(1 / 3 : ℝ)) ≤ t := by
  refine ⟨max 1 ((t⁻¹) ^ 3), le_max_left _ _, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  have hb0 : 0 < b := by linarith
  have h1 : t⁻¹ ≤ b ^ (1 / 3 : ℝ) := by
    have h2 : (t⁻¹ ^ 3) ^ ((3 : ℕ)⁻¹ : ℝ) = t⁻¹ :=
      Real.pow_rpow_inv_natCast (inv_pos.2 ht).le (by norm_num)
    calc t⁻¹ = (t⁻¹ ^ 3) ^ ((3 : ℕ)⁻¹ : ℝ) := h2.symm
      _ ≤ b ^ ((3 : ℕ)⁻¹ : ℝ) :=
        Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hb) (by norm_num)
      _ = b ^ (1 / 3 : ℝ) := by norm_num
  rw [Real.rpow_neg hb0.le]
  have hp : 0 < b ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hb0 _
  calc (b ^ (1 / 3 : ℝ))⁻¹ ≤ (t⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 ht) h1
    _ = t := inv_inv t

theorem asym6 {δ : ℝ} (hδ : 0 < δ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ b : ℝ, B ≤ b →
    Real.log b ^ 9 < Real.sqrt b ∧ (Real.sqrt b)⁻¹ * Real.log b ^ 9 ≤ δ := by
  obtain ⟨C, hC0, hC⟩ := asym1
  obtain ⟨B, hB1, hB⟩ := asym5 (t := min δ (1 / 2) / (C + 1)) (by positivity)
  refine ⟨max B (Real.exp 1), (hB1.trans (le_max_left _ _)), fun b hb => ?_⟩
  have hb1 : 1 ≤ b := hB1.trans ((le_max_left _ _).trans hb)
  have hb0 : 0 < b := by linarith
  have hL : 1 ≤ Real.log b := by
    rw [← Real.exp_le_exp, Real.exp_log hb0]; exact (le_max_right _ _).trans hb
  have hsq : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have h9 : (Real.sqrt b)⁻¹ * Real.log b ^ 9 ≤ (Real.sqrt b)⁻¹ * Real.log b ^ 45 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by norm_num)) (inv_pos.2 hsq).le
  have h2 := h9.trans (hC b hb1)
  have h3 : C * b ^ (-(1 / 3 : ℝ)) ≤ min δ (1 / 2) := by
    have := hB b ((le_max_left _ _).trans hb)
    calc C * b ^ (-(1 / 3 : ℝ)) ≤ (C + 1) * (min δ (1 / 2) / (C + 1)) := by
          gcongr; linarith
      _ = min δ (1 / 2) := by field_simp
  have h4 := h2.trans h3
  refine ⟨?_, h4.trans (min_le_left _ _) |>.trans' (le_refl _)⟩
  have h5 : (Real.sqrt b)⁻¹ * Real.log b ^ 9 < 1 := lt_of_le_of_lt (h4.trans (min_le_right _ _)) (by norm_num)
  rwa [inv_mul_lt_iff₀ hsq, mul_one] at h5

end YMFlow.M1.LocalFn
