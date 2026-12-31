module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smooth radical Taylor remainders for LowExpansionParts (L1926, L2038). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

noncomputable def sqrtPoly (t : ℝ) : ℝ := 1 - t / 2 - t ^ 2 / 8 - t ^ 3 / 16

noncomputable def invSqrtPoly (t : ℝ) : ℝ := 1 + t / 2 + 3 * t ^ 2 / 8 + 5 * t ^ 3 / 16

private theorem sqrtPoly_pos {t : ℝ} (ht : |t| < 1 / 2) : 0 < sqrtPoly t := by
  have h₁ := abs_lt.mp ht
  have h₂ : |t ^ 2| ≤ 1 / 4 := by
    rw [abs_pow]
    calc |t| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht.le 2
      _ = 1 / 4 := by norm_num
  have h₃ : |t ^ 3| ≤ 1 / 8 := by
    rw [pow_succ, abs_mul]
    nlinarith [mul_le_mul h₂ ht.le (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  unfold sqrtPoly
  linarith [le_abs_self (t ^ 2), le_abs_self (t ^ 3)]

private theorem invSqrtPoly_pos {t : ℝ} (ht : |t| < 1 / 2) : 0 < invSqrtPoly t := by
  have h₁ := abs_lt.mp ht
  have h₂ : |t ^ 2| ≤ 1 / 4 := by
    rw [abs_pow]
    calc |t| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht.le 2
      _ = 1 / 4 := by norm_num
  have h₃ : |t ^ 3| ≤ 1 / 8 := by
    rw [pow_succ, abs_mul]
    nlinarith [mul_le_mul h₂ ht.le (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  unfold invSqrtPoly
  linarith [neg_abs_le (t ^ 3), sq_nonneg t]

/-- The error after the cubic approximation of the graph-chart square root has a smooth factor
multiplying the fourth power of the argument. -/
theorem sqrt_cubic_remainder :
    ∃ H : ℝ → ℝ, (∀ t, |t| < 1 / 2 → ContDiffAt ℝ ⊤ H t) ∧
      ∀ t, |t| < 1 / 2 → Real.sqrt (1 - t) - sqrtPoly t = t ^ 4 * H t := by
  let H := fun t : ℝ =>
    -(5 / 64 + t / 64 + t ^ 2 / 256) / (Real.sqrt (1 - t) + sqrtPoly t)
  refine ⟨H, ?_, ?_⟩
  · intro t ht
    have hpos : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    have hd : 0 < Real.sqrt (1 - t) + sqrtPoly t :=
      add_pos (Real.sqrt_pos.2 hpos) (sqrtPoly_pos ht)
    have hn : ContDiffAt ℝ ⊤ (fun t : ℝ => -(5 / 64 + t / 64 + t ^ 2 / 256)) t := by
      fun_prop
    have hsq : ContDiffAt ℝ ⊤ (fun t : ℝ => Real.sqrt (1 - t)) t :=
      (by fun_prop : ContDiffAt ℝ ⊤ (fun t : ℝ => 1 - t) t).sqrt hpos.ne'
    have hp : ContDiffAt ℝ ⊤ sqrtPoly t := by unfold sqrtPoly; fun_prop
    exact hn.div (hsq.add hp) hd.ne'
  · intro t ht
    have hpos : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    have hd : 0 < Real.sqrt (1 - t) + sqrtPoly t :=
      add_pos (Real.sqrt_pos.2 hpos) (sqrtPoly_pos ht)
    dsimp [H]
    rw [← mul_div_assoc]
    apply (eq_div_iff hd.ne').2
    unfold sqrtPoly
    linear_combination (Real.sq_sqrt hpos.le)

/-- The inverse square root has the analogous smooth remainder. -/
theorem invSqrt_cubic_remainder :
    ∃ H : ℝ → ℝ, (∀ t, |t| < 1 / 2 → ContDiffAt ℝ ⊤ H t) ∧
      ∀ t, |t| < 1 / 2 → (Real.sqrt (1 - t))⁻¹ - invSqrtPoly t = t ^ 4 * H t := by
  let H := fun t : ℝ =>
    (35 / 64 + 14 * t / 64 + 35 * t ^ 2 / 256 + 25 * t ^ 3 / 256) /
      (Real.sqrt (1 - t) * (1 + Real.sqrt (1 - t) * invSqrtPoly t))
  refine ⟨H, ?_, ?_⟩
  · intro t ht
    have hpos : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    have hs := Real.sqrt_pos.2 hpos
    have hp := invSqrtPoly_pos ht
    have hd : 0 < Real.sqrt (1 - t) * (1 + Real.sqrt (1 - t) * invSqrtPoly t) := by
      positivity
    have hn : ContDiffAt ℝ ⊤
        (fun t : ℝ => 35 / 64 + 14 * t / 64 + 35 * t ^ 2 / 256 + 25 * t ^ 3 / 256) t := by
      fun_prop
    have hsq : ContDiffAt ℝ ⊤ (fun t : ℝ => Real.sqrt (1 - t)) t :=
      (by fun_prop : ContDiffAt ℝ ⊤ (fun t : ℝ => 1 - t) t).sqrt hpos.ne'
    have hp' : ContDiffAt ℝ ⊤ invSqrtPoly t := by unfold invSqrtPoly; fun_prop
    exact hn.div (hsq.mul (contDiffAt_const.add (hsq.mul hp'))) hd.ne'
  · intro t ht
    have hpos : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    have hs := Real.sqrt_pos.2 hpos
    have hp := invSqrtPoly_pos ht
    have hd : 0 < Real.sqrt (1 - t) * (1 + Real.sqrt (1 - t) * invSqrtPoly t) := by
      positivity
    dsimp [H]
    rw [← mul_div_assoc]
    apply (eq_div_iff hd.ne').2
    calc
      _ = 1 - Real.sqrt (1 - t) ^ 2 * invSqrtPoly t ^ 2 := by
        field_simp
        ring
      _ = _ := by
        rw [Real.sq_sqrt hpos.le]
        unfold invSqrtPoly
        ring

end SigmaModel.LowExpansionAux


