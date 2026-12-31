module

public import Phi44Eps.Defs.S17.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The numbers in the proof of e.junc.cell

The last lines of Steps 3 and 4 of the proof of Proposition 17.8 (paper, lines 7433–7441 and 7476), with e.junc.cond in the form `|E| + 200 ≤ c₄ k`, `Λ^{10k} ≤ e^{Λ/2}`: each contribution is at most
`Λ^{-8} min(1, s/r_*)^{1/2} W` with `W = R^{2α}|u|²`.
-/

public section

namespace Phi44Eps.Proofs.Upper

/-- `(1 + log(1/p))⁹ p^α ≤ 18⁹ p^{1/2}`. -/
theorem log_pow_mul_le {p α : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hα : 1 ≤ α) : (1 + Real.log (1 / p)) ^ 9 * p ^ α ≤ 18 ^ 9 * p ^ (1 / 2 : ℝ) := by
  have h0 : 0 ≤ Real.log (1 / p) := Real.log_nonneg ((one_le_div hp).2 hp1)
  have h1 : 1 + Real.log (1 / p) ≤ 18 * p ^ (-(1 / 18) : ℝ) := by
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (-(1 / 18)))
    rw [Real.log_rpow hp] at h2
    rw [one_div, Real.log_inv]
    linarith only [h2]
  have h3 : (p ^ (-(1 / 18) : ℝ)) ^ 9 = p ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  calc _ ≤ (18 * p ^ (-(1 / 18) : ℝ)) ^ 9 * p ^ α := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [h0]) h1 9) (Real.rpow_nonneg hp.le _)
    _ = 18 ^ 9 * p ^ (-(1 / 2) + α : ℝ) := by rw [mul_pow, h3, mul_assoc, ← Real.rpow_add hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hp1 (by linarith only [hα])) (by positivity)

section

variable {Λ k E : ℝ}

/-- A product of powers of `Λ` is at most `Λ^{-8}`. -/
private theorem pow_mul_rpow_le (hΛ : 1 ≤ Λ) (n : ℕ) {x : ℝ} (h : n + x ≤ -8) : Λ ^ n * Λ ^ x ≤ Λ ^ (-8 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith only [hΛ])]
  exact Real.rpow_le_rpow_of_exponent_le hΛ h

private theorem exp_neg_le (hΛ : 1 ≤ Λ) (hexp : Λ ^ (10 * k) ≤ Real.exp (Λ / 2)) : Real.exp (-Λ) ≤ Λ ^ (-(10 * k)) := by
  have h0 : 0 < Λ := by linarith only [hΛ]
  rw [Real.rpow_neg h0.le, Real.exp_neg]
  exact inv_anti₀ (Real.rpow_pos_of_pos h0 _) (hexp.trans (Real.exp_le_exp.2 (by linarith only [h0])))

private theorem small_num (hE : |E| + 200 ≤ junctionC₄ * k) : 1000 ≤ k ∧ junctionC₄ * k ≤ junctionC₃ * k / 10 ∧ junctionC₃ * k ≤ k / 400 := by
  have h0 := abs_nonneg E
  norm_num [junctionC₄, junctionC₃] at hE ⊢
  refine ⟨by linarith only [hE, h0], by linarith only [hE, h0], by linarith only [hE, h0]⟩

private theorem five_eight (hΛ : 2 ^ 60 ≤ Λ) : 16 * Λ ^ (-8 : ℝ) ≤ Λ ^ (-5 : ℝ) := by
  have h1 : 1 ≤ Λ := le_trans (by norm_num) hΛ
  have h0 : 0 < Λ := by linarith only [h1]
  have e : Λ ^ (-5 : ℝ) = Λ ^ 3 * Λ ^ (-8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h0]
    norm_num
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h0.le _)
  have h2 : 16 ≤ Λ := le_trans (by norm_num) hΛ
  calc 16 ≤ Λ := h2
    _ = Λ ^ 1 := (pow_one Λ).symm
    _ ≤ Λ ^ 3 := pow_le_pow_right₀ h1 (by norm_num)

/-- **The numbers of Step 3**, `s ≤ r_*`. -/
theorem short_numbers {ℓ s R t α C₁ W : ℝ} (hΛ : 2 ^ 60 ≤ Λ) (hE : |E| + 200 ≤ junctionC₄ * k) (hexp : Λ ^ (10 * k) ≤ Real.exp (Λ / 2)) (hα : 3 / 2 ≤ α ∧ α ≤ 8 / 5)
    (hℓ : 0 < ℓ) (hR : R = Λ ^ k * ℓ) (ht : t = Λ ^ (junctionC₃ * k / 4) * ℓ) (hs : 0 < s) (hst : s ≤ t) (hC₁ : 0 < C₁) (hC₁' : C₁ ≤ Λ) (hW : 0 ≤ W) :
    2 * ((ℓ ^ (-α)) ^ 2 * (Λ * cutRadius C₁ Λ R s ^ 9 * s ^ α * (Λ ^ 2 * (Λ ^ (E - junctionC₃ * k / 2) * ℓ ^ α * (Λ ^ 7 * W)) + Real.exp (-Λ) * (Λ ^ 12 * R ^ α * W)) +
        Real.exp (-2 * Λ) * (s / R) * R ^ (2 * α) * (Λ ^ 9 * W)) + Λ ^ 9 * (s / R) ^ (2 * α) * W) ≤
      Λ ^ (-5 : ℝ) * (s / t) ^ (1 / 2 : ℝ) * W := by
  obtain ⟨hk, hk4, hk3⟩ := small_num hE
  have hΛ1 : 1 ≤ Λ := le_trans (by norm_num) hΛ
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  have hEa := le_abs_self E
  set ρ := Λ ^ (junctionC₃ * k / 4) with hρ
  set σ := Λ ^ k with hσ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hΛ0 _
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hΛ0 _
  have hρσ : ρ ≤ σ := Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith only [hk, hk3])
  have ht0 : 0 < t := by rw [ht]; positivity
  have hR0 : 0 < R := by rw [hR]; positivity
  have htR : t ≤ R := by rw [ht, hR]; exact mul_le_mul_of_nonneg_right hρσ hℓ.le
  set p := s / t with hp
  have hp0 : 0 < p := div_pos hs ht0
  have hp1 : p ≤ 1 := (div_le_one ht0).2 hst
  have hsp : s = p * ρ * ℓ := by rw [mul_assoc, ← ht, hp, div_mul_cancel₀ _ ht0.ne']
  set P := p ^ (1 / 2 : ℝ) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg hp0.le _
  -- the powers
  have r1 : ρ ^ α ≤ Λ ^ (2 * (junctionC₃ * k) / 5) := by
    rw [hρ, ← Real.rpow_mul hΛ0.le]
    refine Real.rpow_le_rpow_of_exponent_le hΛ1 ?_
    have : 0 ≤ junctionC₃ * k := by unfold junctionC₃; linarith only [hk]
    nlinarith only [mul_le_mul_of_nonneg_left hα.2 this]
  have r2 : σ ^ α ≤ Λ ^ (2 * k) := by
    rw [hσ, ← Real.rpow_mul hΛ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hΛ1 (by nlinarith only [hα.2, hk])
  have hℓα : 0 < ℓ ^ α := Real.rpow_pos_of_pos hℓ _
  have hinv : ℓ ^ (-α) * ℓ ^ α = 1 := by rw [← Real.rpow_add hℓ, neg_add_cancel, Real.rpow_zero]
  have hsα : s ^ α = p ^ α * ρ ^ α * ℓ ^ α := by rw [hsp, Real.mul_rpow (by positivity) hℓ.le, Real.mul_rpow hp0.le hρ0.le]
  have hRα : R ^ α = σ ^ α * ℓ ^ α := by rw [hR, Real.mul_rpow hσ0.le hℓ.le]
  have hR2α : R ^ (2 * α) = (σ ^ α * ℓ ^ α) ^ 2 := by rw [← hRα, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le, mul_comm]; norm_num
  -- the cut radius
  have hlog : 0 ≤ Real.log (1 / p) := Real.log_nonneg ((one_le_div hp0).2 hp1)
  have hl0 : 0 ≤ cutRadius C₁ Λ R s := by
    unfold cutRadius
    exact mul_nonneg hC₁.le (add_nonneg hΛ0.le (Real.log_nonneg ((one_le_div hs).2 (hst.trans htR))))
  have hl : cutRadius C₁ Λ R s ≤ Λ ^ 3 * (1 + Real.log (1 / p)) := by
    have a1 : R / s = (R / t) * (1 / p) := by rw [hp]; field_simp
    have a2 : Real.log (R / t) ≤ Λ := by
      have b1 : R / t ≤ σ := by
        rw [div_le_iff₀ ht0, hR, ht]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hℓ.le (Real.one_le_rpow hΛ1 (by unfold junctionC₃; linarith only [hk]))) hσ0.le
      have b2 : σ ≤ Real.exp Λ := (Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith only [hk])).trans (hexp.trans (Real.exp_le_exp.2 (by linarith only [hΛ0])))
      exact (Real.log_le_log (by positivity) (b1.trans b2)).trans_eq (Real.log_exp _)
    have a3 : Λ + Real.log (R / s) ≤ 2 * Λ * (1 + Real.log (1 / p)) := by
      rw [a1, Real.log_mul (by positivity) (by positivity)]
      nlinarith only [a2, hlog, hΛ1, mul_nonneg (sub_nonneg.2 hΛ1) hlog]
    have a4 : 2 ≤ Λ := le_trans (by norm_num) hΛ
    calc cutRadius C₁ Λ R s ≤ Λ * (2 * Λ * (1 + Real.log (1 / p))) := mul_le_mul hC₁' a3
          (add_nonneg hΛ0.le (Real.log_nonneg ((one_le_div hs).2 (hst.trans htR)))) hΛ0.le
      _ = 2 * (Λ ^ 2 * (1 + Real.log (1 / p))) := by ring
      _ ≤ Λ * (Λ ^ 2 * (1 + Real.log (1 / p))) := mul_le_mul_of_nonneg_right a4 (by positivity)
      _ = _ := by ring
  have hlp : cutRadius C₁ Λ R s ^ 9 * p ^ α ≤ Λ ^ 28 * P := by
    have a1 : (18 : ℝ) ^ 9 ≤ Λ := le_trans (by norm_num) hΛ
    calc _ ≤ (Λ ^ 3 * (1 + Real.log (1 / p))) ^ 9 * p ^ α := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl0 hl 9) (Real.rpow_nonneg hp0.le _)
      _ = Λ ^ 27 * ((1 + Real.log (1 / p)) ^ 9 * p ^ α) := by ring
      _ ≤ Λ ^ 27 * (18 ^ 9 * P) := mul_le_mul_of_nonneg_left (log_pow_mul_le hp0 hp1 (by linarith only [hα.1])) (by positivity)
      _ ≤ Λ ^ 27 * (Λ * P) := by gcongr
      _ = _ := by ring
  have hex := exp_neg_le hΛ1 hexp
  have hρα : 0 ≤ ρ ^ α := Real.rpow_nonneg hρ0.le _
  have hσα : 0 ≤ σ ^ α := Real.rpow_nonneg hσ0.le _
  -- the four contributions
  have T1 : (ℓ ^ (-α)) ^ 2 * (Λ * cutRadius C₁ Λ R s ^ 9 * s ^ α * (Λ ^ 2 * (Λ ^ (E - junctionC₃ * k / 2) * ℓ ^ α * (Λ ^ 7 * W)))) ≤ Λ ^ (-8 : ℝ) * P * W := by
    have h1 : Λ ^ 38 * (Λ ^ (E - junctionC₃ * k / 2) * Λ ^ (2 * (junctionC₃ * k) / 5)) ≤ Λ ^ (-8 : ℝ) := by
      rw [← Real.rpow_add hΛ0]
      exact pow_mul_rpow_le hΛ1 38 (by push_cast; linarith only [hE, hEa, hk4])
    calc _ = Λ ^ 10 * Λ ^ (E - junctionC₃ * k / 2) * W * (cutRadius C₁ Λ R s ^ 9 * p ^ α) * ρ ^ α * (ℓ ^ (-α) * ℓ ^ α) ^ 2 := by rw [hsα]; ring
      _ = Λ ^ 10 * Λ ^ (E - junctionC₃ * k / 2) * W * (cutRadius C₁ Λ R s ^ 9 * p ^ α) * ρ ^ α := by rw [hinv]; ring
      _ ≤ Λ ^ 10 * Λ ^ (E - junctionC₃ * k / 2) * W * (Λ ^ 28 * P) * Λ ^ (2 * (junctionC₃ * k) / 5) := by gcongr
      _ = Λ ^ 38 * (Λ ^ (E - junctionC₃ * k / 2) * Λ ^ (2 * (junctionC₃ * k) / 5)) * (P * W) := by ring
      _ ≤ Λ ^ (-8 : ℝ) * (P * W) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have T2 : (ℓ ^ (-α)) ^ 2 * (Λ * cutRadius C₁ Λ R s ^ 9 * s ^ α * (Real.exp (-Λ) * (Λ ^ 12 * R ^ α * W))) ≤ Λ ^ (-8 : ℝ) * P * W := by
    have h1 : Λ ^ 41 * (Λ ^ (2 * (junctionC₃ * k) / 5) * Λ ^ (2 * k) * Λ ^ (-(10 * k))) ≤ Λ ^ (-8 : ℝ) := by
      rw [← Real.rpow_add hΛ0, ← Real.rpow_add hΛ0]
      exact pow_mul_rpow_le hΛ1 41 (by push_cast; linarith only [hk, hk3])
    calc _ = Λ ^ 13 * W * (cutRadius C₁ Λ R s ^ 9 * p ^ α) * (ρ ^ α * σ ^ α * Real.exp (-Λ)) * (ℓ ^ (-α) * ℓ ^ α) ^ 2 := by rw [hsα, hRα]; ring
      _ = Λ ^ 13 * W * (cutRadius C₁ Λ R s ^ 9 * p ^ α) * (ρ ^ α * σ ^ α * Real.exp (-Λ)) := by rw [hinv]; ring
      _ ≤ Λ ^ 13 * W * (Λ ^ 28 * P) * (Λ ^ (2 * (junctionC₃ * k) / 5) * Λ ^ (2 * k) * Λ ^ (-(10 * k))) := by gcongr
      _ = Λ ^ 41 * (Λ ^ (2 * (junctionC₃ * k) / 5) * Λ ^ (2 * k) * Λ ^ (-(10 * k))) * (P * W) := by ring
      _ ≤ Λ ^ (-8 : ℝ) * (P * W) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hpP : p ≤ P := by
    calc p = p ^ (1 : ℝ) := (Real.rpow_one p).symm
      _ ≤ P := Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (by norm_num)
  have T3 : (ℓ ^ (-α)) ^ 2 * (Real.exp (-2 * Λ) * (s / R) * R ^ (2 * α) * (Λ ^ 9 * W)) ≤ Λ ^ (-8 : ℝ) * P * W := by
    have h1 : Λ ^ 9 * (Λ ^ (2 * k) * Λ ^ (2 * k) * Λ ^ (-(10 * k))) ≤ Λ ^ (-8 : ℝ) := by
      rw [← Real.rpow_add hΛ0, ← Real.rpow_add hΛ0]
      exact pow_mul_rpow_le hΛ1 9 (by push_cast; linarith only [hk])
    have h2 : s / R ≤ P := (div_le_div_of_nonneg_left hs.le ht0 htR).trans hpP
    have h3 : Real.exp (-2 * Λ) ≤ Λ ^ (-(10 * k)) := (Real.exp_le_exp.2 (by linarith only [hΛ0])).trans hex
    have h4 : 0 ≤ s / R := by positivity
    calc _ = Λ ^ 9 * W * (s / R) * (σ ^ α * σ ^ α * Real.exp (-2 * Λ)) * (ℓ ^ (-α) * ℓ ^ α) ^ 2 := by rw [hR2α]; ring
      _ = Λ ^ 9 * W * (s / R) * (σ ^ α * σ ^ α * Real.exp (-2 * Λ)) := by rw [hinv]; ring
      _ ≤ Λ ^ 9 * W * P * (Λ ^ (2 * k) * Λ ^ (2 * k) * Λ ^ (-(10 * k))) := by gcongr
      _ = Λ ^ 9 * (Λ ^ (2 * k) * Λ ^ (2 * k) * Λ ^ (-(10 * k))) * (P * W) := by ring
      _ ≤ Λ ^ (-8 : ℝ) * (P * W) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have T4 : Λ ^ 9 * (s / R) ^ (2 * α) * W ≤ Λ ^ (-8 : ℝ) * P * W := by
    have h1 : s / R = p * Λ ^ (junctionC₃ * k / 4 - k) := by
      rw [Real.rpow_sub hΛ0, ← hρ, ← hσ, hsp, hR]
      field_simp
    have h2 : (s / R) ^ (2 * α) ≤ P * Λ ^ (-k) := by
      rw [h1, Real.mul_rpow hp0.le (Real.rpow_nonneg hΛ0.le _), ← Real.rpow_mul hΛ0.le]
      refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (by linarith only [hα.1])) (Real.rpow_le_rpow_of_exponent_le hΛ1 ?_) (Real.rpow_nonneg hΛ0.le _) hP0
      nlinarith only [hα.1, hk, hk3]
    have h3 : Λ ^ 9 * Λ ^ (-k) ≤ Λ ^ (-8 : ℝ) := pow_mul_rpow_le hΛ1 9 (by push_cast; linarith only [hk])
    calc _ ≤ Λ ^ 9 * (P * Λ ^ (-k)) * W := by gcongr
      _ = Λ ^ 9 * Λ ^ (-k) * (P * W) := by ring
      _ ≤ Λ ^ (-8 : ℝ) * (P * W) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  have T5 := mul_le_mul_of_nonneg_right (five_eight hΛ) (show 0 ≤ P * W by positivity)
  have T6 : 0 ≤ Λ ^ (-8 : ℝ) * (P * W) := mul_nonneg (Real.rpow_nonneg hΛ0.le _) (by positivity)
  linarith only [T1, T2, T3, T4, T5, T6]

/-- **The numbers of Step 4**, `r_* ≤ s ≤ R`. Here `x = R/s`, `y = (r'/R)²` and `g = ḡ`. -/
theorem long_numbers {W x y g : ℝ} (hΛ : 2 ^ 60 ≤ Λ) (hE : |E| + 200 ≤ junctionC₄ * k) (hg : g = Λ ^ (-(k ^ 2))) (hx : x ≤ Λ ^ k) (hy : y = Λ ^ (-k)) (hW : 0 ≤ W) :
    4 * (Λ ^ 20 * (g * x) * W + Λ ^ 9 * y ^ 2 * W + (Λ ^ (E - junctionC₄ * k) * (Λ ^ 7 * W) + Λ ^ 54 * g ^ 2 * W)) ≤ Λ ^ (-5 : ℝ) * W := by
  obtain ⟨hk, hk4, hk3⟩ := small_num hE
  have hΛ1 : 1 ≤ Λ := le_trans (by norm_num) hΛ
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  have hEa := le_abs_self E
  have hg0 : 0 ≤ g := by rw [hg]; exact Real.rpow_nonneg hΛ0.le _
  have hkk : 1000 * k ≤ k ^ 2 := by nlinarith only [hk]
  have S1 : Λ ^ 20 * (g * x) ≤ Λ ^ (-8 : ℝ) := by
    calc _ ≤ Λ ^ 20 * (g * Λ ^ k) := by gcongr
      _ = Λ ^ 20 * Λ ^ (-(k ^ 2) + k) := by rw [hg, Real.rpow_add hΛ0]
      _ ≤ _ := pow_mul_rpow_le hΛ1 20 (by push_cast; linarith only [hk, hkk])
  have S2 : Λ ^ 9 * y ^ 2 ≤ Λ ^ (-8 : ℝ) := by
    calc _ = Λ ^ 9 * Λ ^ (-k + -k) := by rw [hy, Real.rpow_add hΛ0, pow_two]
      _ ≤ _ := pow_mul_rpow_le hΛ1 9 (by push_cast; linarith only [hk])
  have S3 : Λ ^ 7 * Λ ^ (E - junctionC₄ * k) ≤ Λ ^ (-8 : ℝ) := pow_mul_rpow_le hΛ1 7 (by push_cast; linarith only [hE, hEa])
  have S4 : Λ ^ 54 * g ^ 2 ≤ Λ ^ (-8 : ℝ) := by
    calc _ = Λ ^ 54 * Λ ^ (-(k ^ 2) + -(k ^ 2)) := by rw [hg, Real.rpow_add hΛ0, pow_two]
      _ ≤ _ := pow_mul_rpow_le hΛ1 54 (by push_cast; linarith only [hk, hkk])
  have S := mul_le_mul_of_nonneg_right (show 4 * (Λ ^ 20 * (g * x) + Λ ^ 9 * y ^ 2 + (Λ ^ 7 * Λ ^ (E - junctionC₄ * k) + Λ ^ 54 * g ^ 2)) ≤ Λ ^ (-5 : ℝ) by
    linarith only [S1, S2, S3, S4, five_eight hΛ]) hW
  refine le_trans (le_of_eq ?_) S
  ring

end

end Phi44Eps.Proofs.Upper
