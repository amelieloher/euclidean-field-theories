module

public import SigmaModel.Proofs.Cost.PathLength.Scales

/-!
# Scalar cost conversion for discarded rotations, L5081–L5089
-/

public section

namespace SigmaModel.CostPathLength

theorem sqrt_depth {b h : ℝ} (hb : 1 ≤ b) (_hh : 0 ≤ h)
    (hstep : h ≤ 2 * b ^ (2 / 3 : ℝ)) :
    Real.sqrt (h / b) ≤ 2 * b ^ (-(1 / 6 : ℝ)) := by
  have hb' : 0 < b := by linarith
  have he := Real.rpow_sub hb' (2 / 3 : ℝ) 1
  rw [Real.rpow_one] at he
  have he' : (b ^ (-(1 / 6 : ℝ))) ^ (2 : ℕ) = b ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb'.le]
    norm_num
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, he']
  have h := div_le_div_of_nonneg_right hstep hb'.le
  rw [mul_div_assoc, ← he] at h
  norm_num at h
  nlinarith [Real.rpow_nonneg hb'.le (-(1 / 3 : ℝ))]

theorem first_loss_scale {b : ℝ} (hb : 1 ≤ b) :
    b ^ (-(1 / 2 : ℝ)) + b ^ (-5 : ℝ) ≤ 2 * b ^ (-(1 / 3 : ℝ)) := by
  have h₁ := Real.rpow_le_rpow_of_exponent_le hb (show -(1 / 2 : ℝ) ≤ -(1 / 3 : ℝ) by norm_num)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hb (show (-5 : ℝ) ≤ -(1 / 3 : ℝ) by norm_num)
  linarith

/-- The cost at the finer end of a step, in units of the initial
microscopic length. -/
theorem next_loss_scale {b₀ b b' β h C : ℝ}
    (hb₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (hb' : b ≤ b') (hdouble : b' ≤ 2 * b)
    (hβ : 0 < β) (hh : 0 ≤ h) (hstep : h ≤ 2 * b ^ (2 / 3 : ℝ)) (hC : 0 ≤ C) :
    Real.sqrt (b' / β) *
      (b' ^ (-(1 / 2 : ℝ)) * (Real.sqrt (b₀ / b) * C * Real.sqrt (h / b)) +
        b' ^ (-5 : ℝ)) ≤
      Real.sqrt (b₀ / β) * (4 * C + 1) * b ^ (-(2 / 3 : ℝ)) := by
  have hb1 : 1 ≤ b := hb₀.trans hb
  have hbpos : 0 < b := by linarith
  have hb'pos : 0 < b' := hbpos.trans_le hb'
  have hb₀pos : 0 < b₀ := by linarith
  let w := Real.sqrt (b₀ / β)
  have hw : 0 ≤ w := by positivity
  have hroot : Real.sqrt (b' / β) * Real.sqrt (b₀ / b) ≤ 2 * w := by
    rw [← Real.sqrt_mul (by positivity), show (b' / β) * (b₀ / b) =
      (b₀ / β) * (b' / b) by field_simp, Real.sqrt_mul (by positivity)]
    have h := Real.sqrt_le_sqrt ((div_le_iff₀ hbpos).mpr hdouble)
    have h2 : Real.sqrt (2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    dsimp [w]
    nlinarith [mul_le_mul_of_nonneg_left (h.trans h2) hw]
  have hch := sqrt_depth hb1 hh hstep
  have hα : b' ^ (-(1 / 2 : ℝ)) ≤ b ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hbpos hb' (by norm_num)
  have hpow : b ^ (-(1 / 2 : ℝ)) * b ^ (-(1 / 6 : ℝ)) = b ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_add hbpos]
    norm_num
  have hmain : Real.sqrt (b' / β) *
      (b' ^ (-(1 / 2 : ℝ)) * (Real.sqrt (b₀ / b) * C * Real.sqrt (h / b))) ≤
      w * (4 * C) * b ^ (-(2 / 3 : ℝ)) := by
    calc
      _ = (Real.sqrt (b' / β) * Real.sqrt (b₀ / b)) *
          b' ^ (-(1 / 2 : ℝ)) * C * Real.sqrt (h / b) := by ring
      _ ≤ (2 * w) * b ^ (-(1 / 2 : ℝ)) * C * (2 * b ^ (-(1 / 6 : ℝ))) := by
        gcongr
      _ = _ := by rw [← hpow]; ring
  have herr : Real.sqrt (b' / β) * b' ^ (-5 : ℝ) ≤ w * b ^ (-(2 / 3 : ℝ)) := by
    have he : Real.sqrt (b' / β) = w * Real.sqrt (b' / b₀) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ b₀ / β)]
      congr 1
      field_simp
    rw [he, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hw
    have hs : Real.sqrt (b' / b₀) ≤ b' := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨hb'pos.le, ?_⟩
      have hh := div_le_self hb'pos.le hb₀
      nlinarith [mul_nonneg (show 0 ≤ b' - 1 by linarith) hb'pos.le]
    calc
      _ ≤ b' * b' ^ (-5 : ℝ) := by gcongr
      _ = b' ^ (-4 : ℝ) := by
        have he := Real.rpow_add hb'pos 1 (-5)
        rw [Real.rpow_one] at he
        rw [← he]
        norm_num
      _ ≤ b ^ (-4 : ℝ) := Real.rpow_le_rpow_of_nonpos hbpos hb' (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
  rw [mul_add]
  nlinarith only [hmain, herr]

end SigmaModel.CostPathLength
