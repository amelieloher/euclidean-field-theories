module

public import YMFlow.M2.Proofs.TorusMoment.Pererror
public import YMFlow.M1.Statements.Basics
import YMFlow.Lib.Laplace.Laplace01

/-!
# The powers: `C β exp(-cP/(1 + log²β)) ≤ C_j β^{-j}`

By M1 Side, `P ≥ exp((β/2 - β_* - κ log b)/κ)`, so `β² ≤ M P`; then `β ≤ (5M/c) x` with
`x = cP/(1 + log²β)` (`log²β ≤ 4β`), and `x^n e^{-x} ≤ n!`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

theorem beta_sq_le {κ A β P : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hP : Real.exp ((β / 2 - A) / κ) ≤ P) : β ^ 2 ≤ 8 * κ ^ 2 * Real.exp (A / κ) * P := by
  have h1 := Real.pow_div_factorial_le_exp (x := β / (2 * κ)) (by positivity) 2
  simp only [Nat.factorial_two, Nat.cast_ofNat] at h1
  have e1 : Real.exp ((β / 2 - A) / κ) = Real.exp (β / (2 * κ)) * Real.exp (-(A / κ)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [e1] at hP
  have h2 : Real.exp (A / κ) * Real.exp (-(A / κ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : (β / (2 * κ)) ^ 2 / 2 * Real.exp (-(A / κ)) ≤ P :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans hP
  have h4 : β ^ 2 = 8 * κ ^ 2 * Real.exp (A / κ) * ((β / (2 * κ)) ^ 2 / 2 * Real.exp (-(A / κ))) := by
    field_simp
    rw [mul_assoc (β ^ 2 * 8), h2]
    norm_num
  rw [h4]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

theorem beta_pow_exp_le {c β P M : ℝ} (hc : 0 < c) (hβ : 3 ≤ β) (hP : 0 < P) (hM : β ^ 2 ≤ M * P)
    (n : ℕ) :
    β ^ n * Real.exp (-(c * P / (1 + Real.log β ^ 2))) ≤ n.factorial * (5 * M / c) ^ n := by
  have hl := log_sq_le (show (1 : ℝ) ≤ β by linarith)
  have hd : 0 < 1 + Real.log β ^ 2 := by positivity
  set x := c * P / (1 + Real.log β ^ 2)
  have hx : 0 ≤ x := by positivity
  have hM0 : 0 ≤ M := by
    by_contra h
    push Not at h
    have : M * P < 0 := mul_neg_of_neg_of_pos h hP
    nlinarith
  have hbx : β ≤ 5 * M / c * x := by
    have e1 : 5 * M / c * x = 5 * (M * P) / (1 + Real.log β ^ 2) := by
      simp only [x]; field_simp
    rw [e1, le_div_iff₀ hd]
    nlinarith
  have hpow : β ^ n ≤ (5 * M / c) ^ n * x ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hbx n
  calc β ^ n * Real.exp (-x) ≤ (5 * M / c) ^ n * x ^ n * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (5 * M / c) ^ n * (x ^ n * Real.exp (-x)) := by ring
    _ ≤ (5 * M / c) ^ n * n.factorial :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le x hx n) (by positivity)
    _ = _ := by ring

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **The powers clause.** -/
theorem powers (hSide : _root_.YMFlow.Side.Stmt N ε K) {C' c' : ℝ} (hc' : 0 < c') (hC' : 0 < C')
    (hPer : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), |F.abar m hm - F.βs m| ≤ C' * F.βs m *
      Real.exp (-(c' * ((F.side m : ℕ) : ℝ) / (1 + Real.log (F.βs m) ^ 2)))) (j : ℕ) :
    ∃ Cj : ℝ, 0 < Cj ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
      C' * F.βs m * Real.exp (-(c' * ((F.side m : ℕ) : ℝ) / (1 + Real.log (F.βs m) ^ 2))) ≤
          Cj * F.βs m ^ (-(j : ℝ)) ∧
        |F.abar m hm - F.βs m| ≤ Cj * F.βs m ^ (-(j : ℝ)) := by
  have hκ : 0 < kappa N := (@Lib.Laplace.kappa_pos _ K.two_le_N)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = K.βstar + kappa N * Real.log K.b := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = 8 * kappa N ^ 2 * Real.exp (A / kappa N) := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMd]; positivity
  obtain ⟨Kj, hKjd⟩ : ∃ Kj : ℝ, Kj = ((j + 1).factorial : ℝ) * (5 * M / c') ^ (j + 1) := ⟨_, rfl⟩
  have hKj : 0 < Kj := by rw [hKjd]; have := (j + 1).factorial_pos; positivity
  refine ⟨C' * Kj, by positivity, fun F m hm => ?_⟩
  have hβ : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hβ0 : 0 < F.βs m := by linarith
  obtain ⟨_, hS2, hS3⟩ := hSide F m hm
  have hPpos : (0 : ℝ) < ((F.side m : ℕ) : ℝ) := by positivity
  have hexp : Real.exp ((F.βs m / 2 - A) / kappa N) ≤ ((F.side m : ℕ) : ℝ) := by
    refine le_trans ?_ hS2
    have : (F.βs m / 2 - A) / kappa N =
        (F.βs m / 2 - K.βstar - kappa N * Real.log K.b) / kappa N := by rw [hA]; ring
    rw [this]; exact hS3
  have hsq := beta_sq_le hκ hβ0.le hexp
  rw [← hMd] at hsq
  have hb := beta_pow_exp_le hc' hβ hPpos hsq (j + 1)
  rw [← hKjd] at hb
  have hrp : F.βs m ^ (-(j : ℝ)) = (F.βs m ^ j)⁻¹ := by
    rw [Real.rpow_neg hβ0.le, Real.rpow_natCast]
  have hfirst : C' * F.βs m * Real.exp (-(c' * ((F.side m : ℕ) : ℝ) / (1 + Real.log (F.βs m) ^ 2))) ≤
      C' * Kj * F.βs m ^ (-(j : ℝ)) := by
    rw [hrp]
    have hj : 0 < F.βs m ^ j := by positivity
    have e1 : C' * F.βs m * Real.exp (-(c' * ((F.side m : ℕ) : ℝ) / (1 + Real.log (F.βs m) ^ 2))) =
        C' * (F.βs m ^ j)⁻¹ * (F.βs m ^ (j + 1) *
          Real.exp (-(c' * ((F.side m : ℕ) : ℝ) / (1 + Real.log (F.βs m) ^ 2)))) := by
      field_simp
      ring
    rw [e1]
    calc C' * (F.βs m ^ j)⁻¹ * (F.βs m ^ (j + 1) *
          Real.exp (-(c' * ((F.side m : ℕ) : ℝ) / (1 + Real.log (F.βs m) ^ 2))))
        ≤ C' * (F.βs m ^ j)⁻¹ * Kj := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  exact ⟨hfirst, (hPer F m hm).trans hfirst⟩

end YMFlow.M2.Proofs.TorusMoment
