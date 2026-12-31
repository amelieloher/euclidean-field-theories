module

public import SigmaModel.Proofs.Mob.TrialGradient.Scales

/-! The scalar normalization of the fine-cell pairing at L5553–L5555. -/

public section

namespace SigmaModel.MobTrialPairing

open Real MobTrialGradientProof

theorem amplitude_eq_sqrt {n : ℕ} (hn : 3 ≤ n) {β b : ℝ}
    (hβ : 0 < β) (hb : 0 < b) :
    mobAmplitude n β b = Real.sqrt (mobilityScale n β b) * Real.sqrt (b/β) := by
  have hν := amplitude_exponent hn
  have hx : 0 < b/β := by positivity
  have hsq : mobAmplitude n β b ^ 2 = (b/β) * mobilityScale n β b := by
    unfold mobAmplitude spinAmplitude mobilityScale
    rw [← rpow_natCast, ← rpow_mul hx.le]
    have he : spinNu n 1 * (↑(2:ℕ) : ℝ) = 1 + ((n : ℝ)-2)⁻¹ := by
      push_cast
      linarith [hν.2.2]
    rw [he, rpow_add hx, rpow_one]
  have hs : (Real.sqrt (mobilityScale n β b) * Real.sqrt (b/β))^2 =
      (b/β) * mobilityScale n β b := by
    rw [mul_pow, Real.sq_sqrt (by unfold mobilityScale; positivity), Real.sq_sqrt hx.le, mul_comm]
  have hpos : 0 ≤ mobAmplitude n β b := by unfold mobAmplitude spinAmplitude; positivity
  exact (sq_eq_sq₀ hpos (by positivity)).mp (hsq.trans hs.symm)

theorem scalar_ratio {n : ℕ} (hn : 3 ≤ n) {β b b' C Ca α : ℝ}
    (hβ : 0 < β) (hb : 1 ≤ b) (hbb : b ≤ b') (hC : 0 ≤ C)
    (hgap : b'-b ≤ C*(1+Real.log b)) (hCa : 0 ≤ Ca)
    (hα : |α-1| ≤ Ca/b') (hlarge : 2*Ca ≤ b) :
    let lam := mobAmplitude n β b'/α /
      (Real.sqrt (mobilityScale n β b)*Real.sqrt (b/β))
    0 < α ∧ 0 ≤ lam ∧ |lam-1| ≤ (8*C+2*Ca)*mobEpsilon b^2 := by
  dsimp only
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hb' : 0 < b' := hb₀.trans_le hbb
  have hν := amplitude_exponent hn
  have hsmall : |α-1| ≤ 1/2 :=
    hα.trans ((div_le_iff₀ hb').2 (by linarith))
  obtain ⟨hlo,hhi⟩ := abs_le.mp hsmall
  have hα₀ : 0 < α := by linarith
  have hαerr : |α-1| ≤ Ca * mobEpsilon b^2 := by
    refine hα.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_anti₀ hb₀ hbb).trans (epsilon_bounds hb).2.2.1) hCa
  rw [← amplitude_eq_sqrt hn hβ hb₀, div_div, mul_comm α, ← div_div]
  have he : mobAmplitude n β b' / mobAmplitude n β b = (b'/b)^spinNu n 1 := by
    unfold mobAmplitude spinAmplitude
    rw [← div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [he]
  have hx : 1 ≤ b'/b := (one_le_div hb₀).2 hbb
  have hlow := one_le_rpow hx hν.1
  have hhigh : (b'/b)^spinNu n 1 ≤ b'/b := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx hν.2.1
  have hδ : (b'/b)^spinNu n 1 - 1 ≤ 4*C*mobEpsilon b^2 := by
    calc
      _ ≤ (b'-b)/b := by rw [sub_div, div_self hb₀.ne']; linarith
      _ ≤ C*((1+log b)/b) := by rw [← mul_div_assoc]; gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (epsilon_bounds hb).2.2.2 hC]
  refine ⟨hα₀, by positivity, ?_⟩
  rw [show (b'/b)^spinNu n 1 / α - 1 = ((b'/b)^spinNu n 1 - α)/α by field_simp,
    abs_div, abs_of_pos hα₀]
  apply (div_le_iff₀ hα₀).2
  have htt := abs_sub_le ((b'/b)^spinNu n 1) 1 α
  rw [abs_of_nonneg (sub_nonneg.mpr hlow), abs_sub_comm 1] at htt
  have ht := mul_le_mul_of_nonneg_left (show 1/2 ≤ α by linarith)
    (show 0 ≤ (8*C+2*Ca)*mobEpsilon b^2 by positivity)
  nlinarith

end SigmaModel.MobTrialPairing
