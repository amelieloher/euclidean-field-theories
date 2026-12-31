module

public import SigmaModel.Proofs.JoinCont.Port.Three.ParameterLemmas

/-! # Parameter choice for the collar with small excess, P2:L4158–4219

Target `JoinContRingParameters` (referee C2), from the logarithmic cutoff
`JoinContLogCutoff`, the choice of a circle `JoinContCircle` and the cover bound
`JoinContAnnulusBound`, which are taken as hypotheses by name.
-/

public section

namespace SigmaModel

open JoinContRingParameters in
/-- The initial potential and collar budget for small excess. -/
theorem JoinContRingParameters.proof_of (h1 : JoinContLogCutoff.Stmt) (h2 : JoinContCircle.Stmt)
    (h3 : JoinContAnnulusBound.Stmt) : JoinContRingParameters.Stmt := by
  intro C G α a hC hG hα hα1 ha
  obtain ⟨C₁, hC₁, h1⟩ := h1
  obtain ⟨C₂, hC₂, h3⟩ := h3
  have e1 : 1 < Real.exp 1 := by rw [Real.one_lt_exp_iff]; norm_num
  have ha0 : 0 < a := by linarith
  -- the additive constant of t = 2 log r + k
  set P := 192 * 32 * C * C₂ * G * Real.exp 1 ^ 2 / α with hP
  have hP1 : 1 ≤ P := by
    rw [hP, le_div_iff₀ hα]
    have : 1 ≤ C * C₂ * G * Real.exp 1 ^ 2 := by
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hC₂) hG
      exact one_le_mul_of_one_le_of_one_le this (one_le_pow₀ e1.le)
    nlinarith
  set k := 2 * Real.log a + Real.log P with hk
  have hk0 : 0 ≤ k := by
    have := Real.log_nonneg ha
    have := Real.log_nonneg hP1
    linarith
  set M := 1 + 1024 * C₁ ^ 2 * (2 + k) / α ^ 2 with hM
  have hM0 : 0 ≤ 1024 * C₁ ^ 2 * (2 + k) / α ^ 2 := by positivity
  have hM1 : 1 ≤ M := by linarith
  set r := a * Real.exp M with hr
  have hr0 : 0 < r := by positivity
  have har : a < r := by
    have : 1 < Real.exp M := by rw [Real.one_lt_exp_iff]; linarith
    rw [hr]; exact lt_mul_of_one_lt_right ha0 this
  have hera : Real.exp 1 * a ≤ r := by
    rw [hr, mul_comm]; gcongr
  have hr1 : 1 ≤ r := by linarith
  obtain ⟨χ, hχ, hχi⟩ := h1 a r ha hera
  set B := C₂ * G * (Real.exp 1 * r) ^ 2 with hB
  have hB1 : 1 ≤ B := by
    have : 1 ≤ Real.exp 1 * r := one_le_mul_of_one_le_of_one_le e1.le hr1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₂ hG)
      (one_le_pow₀ this)
  have hsB : Real.sqrt B ^ 2 = B := Real.sq_sqrt (by linarith)
  have hsB1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.2 hB1
  set s := α / (32 * C * B) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 / 16 := by
    rw [hs, div_lt_iff₀ (by positivity)]
    have : 1 ≤ C * B := one_le_mul_of_one_le_of_one_le hC hB1
    linarith
  set A := 32 * C * Real.sqrt B / α with hA
  have hA0 : 12 ≤ A := by
    rw [hA, le_div_iff₀ hα]
    have : 1 ≤ C * Real.sqrt B := one_le_mul_of_one_le_of_one_le hC hsB1
    linarith
  have hbig : 1 < P * r ^ 2 :=
    one_lt_mul_of_le_of_lt hP1 (one_lt_pow₀ (by linarith) two_ne_zero)
  set t := Real.log (P * r ^ 2) with ht
  have ht0 : 0 < t := Real.log_pos hbig
  have ht1 : t = 2 * M + k := by
    rw [ht, Real.log_mul (by positivity) (by positivity), hr, mul_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp, hk]
    push_cast; ring
  have hΛ : Real.log (r / a) = M := by
    rw [hr, mul_div_cancel_left₀ _ ha0.ne', Real.log_exp]
  obtain ⟨hint, hle⟩ := hχi t ht0.le
  rw [hΛ] at hle
  have hdens : 8 / α * (C₁ * Real.sqrt t / M) ≤ 1 / 4 := by
    have h' : Real.sqrt t ≤ α * M / (32 * C₁) := by
      rw [Real.sqrt_le_left (by positivity), ht1, div_pow, le_div_iff₀ (by positivity)]
      have hh : 1024 * C₁ ^ 2 * (2 + k) ≤ α ^ 2 * M := by
        have : 1024 * C₁ ^ 2 * (2 + k) / α ^ 2 ≤ M := by linarith
        rw [div_le_iff₀ (by positivity)] at this; linarith
      have h3 : 2 * M + k ≤ (2 + k) * M := by
        have := mul_le_mul_of_nonneg_left hM1 hk0
        linarith
      calc (2 * M + k) * (32 * C₁) ^ 2 ≤ ((2 + k) * M) * (32 * C₁) ^ 2 := by gcongr
        _ = 1024 * C₁ ^ 2 * (2 + k) * M := by ring
        _ ≤ α ^ 2 * M * M := by gcongr
        _ = (α * M) ^ 2 := by ring
    calc 8 / α * (C₁ * Real.sqrt t / M) ≤ 8 / α * (C₁ * (α * M / (32 * C₁)) / M) := by gcongr
      _ = 1 / 4 := by field_simp; norm_num
  have hcirc : A * Real.exp (-t) * (24 * Real.sqrt B) ≤ 1 / 8 := by
    rw [Real.exp_neg, ht, Real.exp_log (by positivity)]
    refine le_of_eq ?_
    have : A * (24 * Real.sqrt B) = 24 * 32 * C * B / α := by
      calc A * (24 * Real.sqrt B) = 24 * 32 * C * Real.sqrt B ^ 2 / α := by rw [hA]; ring
        _ = _ := by rw [hsB]
    rw [mul_right_comm, this, hB, hP]
    field_simp
    norm_num
  refine ⟨_, r, B, s, A, t, χ, har, outer_gt ha0 har, hB1, hs0, hs1, hA0, ht0, hχ, ?_, ?_⟩
  · have q1 : C * (s * B) = α / 32 := by rw [hs]; field_simp
    have q2 : C * ((1 / A) ^ 2 / s) = α / 32 := by
      have : (1 / A) ^ 2 = α ^ 2 / (1024 * C ^ 2 * B) := by
        have h2 : A ^ 2 = 1024 * C ^ 2 * B / α ^ 2 := by
          rw [hA, div_pow, mul_pow, hsB]; ring
        rw [one_div, inv_pow, h2, inv_div]
      rw [this, hs]; field_simp; norm_num
    rw [mul_add, q1, q2]; linarith
  · intro R hR v hv hG' c ν hν hν'
    have hb := outer_gt ha0 har
    have hsub : joinContAnnulus r (Real.exp 1 * r) ⊆
        joinContAnnulus a (2 * Real.exp 1 * r ^ 2 / a) :=
      fun x hx => ⟨har.trans hx.1, hx.2.trans hb⟩
    obtain ⟨ρ, hρ, hT, hband⟩ := h2 R r B s hr0 (by linarith) hB1 hs0 hs1 v hv
      (h3 R r (Real.exp 1 * r) G hr1 (lt_mul_of_one_lt_left hr0 (Real.one_lt_exp_iff.2 one_pos))
        (by linarith) hG v hv fun z hz => hG' z (hsub hz))
    obtain ⟨b1, b2, b3⟩ := band_plateau hr0 hs1 hρ
    refine ⟨ρ, b1.trans hsub, b2.trans hb,
      fun x hx => hχ.2.2.2.2 x (b3 x hx).1 (b3 x hx).2, ?_⟩
    have : Real.exp ρ < Real.exp (ρ + 4 * s) := Real.exp_lt_exp.2 (by linarith)
    exact potential_start hα hν' (by linarith) hB1 hs0 ht0.le (by linarith) hv c hint hle hdens
      hcirc hT hband

end SigmaModel
