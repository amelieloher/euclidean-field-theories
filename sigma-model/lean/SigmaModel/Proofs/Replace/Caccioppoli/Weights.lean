module

public import SigmaModel.Statements.Replace.Spread

/-! Weighted-gradient estimates for CompactReplaceCaccioppoli (P2:L1332–1351). -/

public section

namespace SigmaModel.ReplaceCaccioppoli

open Compact Replace

noncomputable section

theorem scale_nonneg {lam t : ℝ} (h : 0 ≤ lam) : 0 ≤ scale lam t := by
  unfold scale
  positivity

theorem scale_mono {lam : ℝ} (h : 0 ≤ lam) : Monotone (scale lam) := by
  intro s t hst
  unfold scale
  gcongr

theorem W_nonneg {lam t : ℝ} (hl : 0 ≤ lam) (ht : 0 ≤ t) : 0 ≤ W lam t := by
  unfold W
  positivity

theorem W_eq_scale (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    W lam t = scale lam t * t^2 := by
  unfold W scale p
  rw [Real.sqrt_eq_rpow, show (5 / 2 : ℝ) = 2 + 1/2 by norm_num,
    Real.rpow_add' ht (by norm_num : (2:ℝ) + 1/2 ≠ 0), Real.rpow_two]
  ring

theorem weightedGradient_norm_sq {lam : ℝ} (hl : 0 ≤ lam) (v : Amb 3) :
    ‖weightedGradient lam v‖^2 = W lam ‖v‖ := by
  rw [weightedGradient, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (scale_nonneg hl), W_eq_scale lam (norm_nonneg _)]

private theorem sqrt_scale_ratio {lam s t : ℝ} (hl : 0 ≤ lam) (hs : 0 ≤ s)
    (hst : s ≤ t) : s * Real.sqrt (scale lam t) ≤ t * Real.sqrt (scale lam s) := by
  have ht := hs.trans hst
  have h₁ : s * Real.sqrt t ≤ t * Real.sqrt s := by
    calc
      s * Real.sqrt t = Real.sqrt s * (Real.sqrt s * Real.sqrt t) := by
        rw [← mul_assoc, Real.mul_self_sqrt hs]
      _ ≤ Real.sqrt s * (Real.sqrt t * Real.sqrt t) := by gcongr
      _ = _ := by rw [Real.mul_self_sqrt ht, mul_comm]
  have h₂ : s * scale lam t ≤ t * scale lam s := by
    unfold scale
    nlinarith [mul_le_mul_of_nonneg_left h₁ hl]
  have h₃ := Real.sqrt_le_sqrt (scale_mono hl hst)
  have h₄ : 0 < Real.sqrt (scale lam s) := Real.sqrt_pos.2 (by unfold scale; positivity)
  apply (le_of_mul_le_mul_right ?_ h₄)
  calc
    s * Real.sqrt (scale lam t) * Real.sqrt (scale lam s)
        ≤ s * (Real.sqrt (scale lam t) * Real.sqrt (scale lam t)) := by
          rw [mul_assoc]; gcongr
    _ = s * scale lam t := by rw [Real.mul_self_sqrt (scale_nonneg hl)]
    _ ≤ t * scale lam s := h₂
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (scale_nonneg hl)]

private theorem weightedGradient_increment_aux {lam : ℝ} (hl : 0 ≤ lam)
    (v w : Amb 3) (hvw : ‖v‖ ≤ ‖w‖) :
    ‖weightedGradient lam w - weightedGradient lam v‖ ≤
      2 * Real.sqrt (scale lam ‖w‖) * ‖w-v‖ := by
  let a := Real.sqrt (scale lam ‖w‖)
  let b := Real.sqrt (scale lam ‖v‖)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hab : b ≤ a := Real.sqrt_le_sqrt (scale_mono hl hvw)
  have hdiff : ‖w‖ - ‖v‖ ≤ ‖w-v‖ := by
    have h := norm_sub_norm_le w v
    exact h
  have hr := sqrt_scale_ratio hl (norm_nonneg v) hvw
  change ‖v‖ * a ≤ ‖w‖ * b at hr
  have hcost : (a-b) * ‖v‖ ≤ a * ‖w-v‖ := by
    have h₀ : (a-b) * ‖v‖ ≤ a * (‖w‖-‖v‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hvw (sub_nonneg.mpr hab)]
    exact h₀.trans (mul_le_mul_of_nonneg_left hdiff ha)
  change ‖a • w - b • v‖ ≤ _
  rw [show a • w - b • v = a • (w-v) + (a-b) • v by
    rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg (sub_nonneg.mpr hab)]
  linarith

theorem weightedGradient_increment {lam : ℝ} (hl : 0 ≤ lam) (v w : Amb 3) :
    ‖weightedGradient lam w - weightedGradient lam v‖^2 ≤
      4 * scale lam (‖v‖+‖w‖) * ‖w-v‖^2 := by
  have bound (v w : Amb 3) (hvw : ‖v‖ ≤ ‖w‖) :
      ‖weightedGradient lam w - weightedGradient lam v‖^2 ≤
        4 * scale lam (‖v‖+‖w‖) * ‖w-v‖^2 := by
    have h := weightedGradient_increment_aux hl v w hvw
    calc
      _ ≤ (2 * Real.sqrt (scale lam ‖w‖) * ‖w-v‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = 4 * scale lam ‖w‖ * ‖w-v‖^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (scale_nonneg hl)]; ring
      _ ≤ _ := by
        gcongr
        exact scale_mono hl (le_add_of_nonneg_left (norm_nonneg v))
  rcases le_total ‖v‖ ‖w‖ with h | h
  · exact bound v w h
  · simpa only [norm_sub_rev (weightedGradient lam v) (weightedGradient lam w),
      norm_sub_rev v w, add_comm ‖w‖ ‖v‖] using bound w v h

theorem weighted_mixed {lam s t r : ℝ} (hl : 0 ≤ lam)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    scale lam (s+t) * r^2 ≤ 2 * (W lam s + W lam t + W lam r) := by
  have hmix (s : ℝ) (hs : 0 ≤ s) :
      Real.sqrt s * r^2 ≤ Real.sqrt s * s^2 + Real.sqrt r * r^2 := by
    rcases le_total s r with h | h
    · have h' := Real.sqrt_le_sqrt h
      exact (mul_le_mul_of_nonneg_right h' (sq_nonneg r)).trans
        (le_add_of_nonneg_left (by positivity))
    · have h' := pow_le_pow_left₀ hr h 2
      exact (mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg s)).trans
        (le_add_of_nonneg_right (by positivity))
  have hsqrt : Real.sqrt (s+t) ≤ Real.sqrt s + Real.sqrt t := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    rw [Real.mul_self_sqrt (by positivity)]
    have hss := Real.mul_self_sqrt hs
    have htt := Real.mul_self_sqrt ht
    nlinarith [mul_nonneg (Real.sqrt_nonneg s) (Real.sqrt_nonneg t)]
  rw [W_eq_scale lam hs, W_eq_scale lam ht, W_eq_scale lam hr]
  unfold scale
  have h := mul_le_mul_of_nonneg_left hsqrt hl
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg r)
  have h₁ := mul_le_mul_of_nonneg_left (hmix s hs) hl
  have h₂ := mul_le_mul_of_nonneg_left (hmix t ht) hl
  nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg r,
    mul_nonneg hl (mul_nonneg (Real.sqrt_nonneg s) (sq_nonneg s)),
    mul_nonneg hl (mul_nonneg (Real.sqrt_nonneg t) (sq_nonneg t))]

end
end SigmaModel.ReplaceCaccioppoli
