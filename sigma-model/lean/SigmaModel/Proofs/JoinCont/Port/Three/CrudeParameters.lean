module

public import SigmaModel.Proofs.JoinCont.Port.Three.ParameterLemmas
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Parameter choice for the crude collar, P2:L4158–4219

Target `JoinContCrudeParameters` (referee C2), from the logarithmic cutoff
`JoinContLogCutoff`, the choice of a circle `JoinContCircle` and the cover bound
`JoinContAnnulusBound`, which are taken as hypotheses by name.
-/

public section

namespace SigmaModel

open JoinContRingParameters in
/-- Crude form of the parameter choice, with `s` and `A` independent of the threshold. -/
theorem JoinContCrudeParameters.proof_of (h1 : JoinContLogCutoff.Stmt)
    (h2 : JoinContCircle.Stmt) (h3 : JoinContAnnulusBound.Stmt) :
    JoinContCrudeParameters.Stmt := by
  intro C G a hC hG ha
  obtain ⟨C₁, hC₁, h1⟩ := h1
  obtain ⟨C₂, hC₂, h3⟩ := h3
  have e1 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have ha0 : 0 < a := by linarith
  set r := Real.exp 1 * a with hr
  have hr0 : 0 < r := by positivity
  have har : a < r := by
    rw [hr]; exact lt_mul_of_one_lt_left ha0 (by linarith)
  obtain ⟨χ, hχ, hχi⟩ := h1 a r ha le_rfl
  have hout : 2 * Real.exp 1 * r ^ 2 / a < Real.exp 4 * a := by
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have e : 2 * Real.exp 1 * r ^ 2 / a = 2 * Real.exp 1 ^ 3 * a := by
      rw [hr]; field_simp
    have h3' : 0 < Real.exp 1 ^ 3 := by positivity
    rw [e, h4, pow_succ' (Real.exp 1) 3]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right e1 h3') ha0
  have hrb : Real.exp 1 * r < Real.exp 4 * a := (outer_gt ha0 har).trans hout
  set B := C₂ * G * (Real.exp 4 * a) ^ 2 with hB
  have e4 : 1 < Real.exp 4 := by rw [Real.one_lt_exp_iff]; norm_num
  have hB1 : 1 ≤ B := by
    have : 1 ≤ Real.exp 4 * a := one_le_mul_of_one_le_of_one_le e4.le ha
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₂ hG)
      (one_le_pow₀ this)
  have hsB1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.2 hB1
  set t := Real.log (12 * 192 * Real.sqrt B) with ht
  have ht0 : 0 < t := Real.log_pos (by linarith)
  obtain ⟨hint, hle⟩ := hχi t ht0.le
  have hΛ : Real.log (r / a) = 1 := by rw [hr, mul_div_cancel_right₀ _ ha0.ne', Real.log_exp]
  rw [hΛ, div_one] at hle
  set F := 4 * (B + 1) + 8 * (C * (1 / 32 * B + (1 / 12) ^ 2 / (1 / 32))) +
    32 * (C₁ * Real.sqrt t) with hF
  have p1 : 0 ≤ C₁ * Real.sqrt t := by positivity
  have p2 : 0 ≤ C * (1 / 32 * B + (1 / 12) ^ 2 / (1 / 32)) := by positivity
  have hF0 : 0 < F := by positivity
  refine ⟨F, B + 1, B, 1 / 32, 12, t, χ, hF0, by linarith, by linarith, hB1, by norm_num,
    by norm_num, le_rfl, ht0, ⟨hχ.1, hχ.2.1, hχ.2.2.1.trans fun x hx => ⟨hx.1, hx.2.trans hout⟩,
    hχ.2.2.2.1, hχ.2.2.2.2⟩, by linarith, ?_⟩
  intro R hR v hv hG'
  have hE := h3 R a (Real.exp 4 * a) G ha (lt_mul_of_one_lt_left ha0 e4) hR hG v hv hG'
  refine ⟨by linarith, fun c => ?_⟩
  have hsub : joinContAnnulus r (Real.exp 1 * r) ⊆ joinContAnnulus a (Real.exp 4 * a) :=
    fun x hx => ⟨har.trans hx.1, hx.2.trans hrb⟩
  have hdisk : joinContAnnulus a (Real.exp 4 * a) ⊆ joinContDisk R := fun x hx => by
    simp only [joinContDisk, Metric.mem_closedBall, dist_zero_right]
    linarith [hx.2]
  obtain ⟨ρ, hρ, hT, hband⟩ := h2 R r B (1 / 32) hr0 (by linarith) hB1 (by norm_num)
    (by norm_num) v hv
    ((joinCont_energy_mono (ρ := R) (by linarith) hv hsub hdisk).trans hE)
  obtain ⟨b1, b2, b3⟩ := band_plateau hr0 (by norm_num : (1:ℝ) / 32 < 1 / 16) hρ
  refine ⟨ρ, b1.trans hsub, b2.trans hrb,
    fun x hx => hχ.2.2.2.2 x (b3 x hx).1 (b3 x hx).2, ?_⟩
  have : Real.exp ρ < Real.exp (ρ + 4 * (1 / 32)) := Real.exp_lt_exp.2 (by linarith)
  refine potential_start hF0 (by linarith) (by norm_num) hB1 (by norm_num) ht0.le
    (by linarith) hv c hint hle ?_ ?_ hT hband
  · rw [div_mul_eq_mul_div, div_le_iff₀ hF0]; linarith
  · rw [Real.exp_neg, ht, Real.exp_log (by positivity)]
    refine le_of_eq ?_
    field_simp
    norm_num

end SigmaModel
