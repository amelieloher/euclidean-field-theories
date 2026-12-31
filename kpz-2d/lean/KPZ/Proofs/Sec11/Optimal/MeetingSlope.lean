module

public import KPZ.Proofs.Sec11.Optimal.MeetingEstimate
import Mathlib.Tactic.Linarith

/-! # Summable changes of the backward slopes -/

namespace KPZ.MeetingPartition

public noncomputable section

theorem meeting_excess_square {K W m E e : ℝ} (hK : 1 ≤ K) (hW : 1 ≤ W)
    (hm : 0 ≤ m) (he : 0 ≤ e) (hE : E ≤ 2 * m + K * W * (1 + e ^ 2)) :
    2 * E ≤ W * (4 * (1 + K) * (1 + Real.sqrt m + e)) ^ 2 := by
  let A := 1 + Real.sqrt m + e
  let J := 4 * (1 + K)
  have hs := Real.sqrt_nonneg m
  have hA : 1 + m + e ^ 2 ≤ A ^ 2 := by
    dsimp [A]
    nlinarith only [Real.sq_sqrt hm, hs, he, mul_nonneg hs he]
  have hM : 0 ≤ W * (4 + 2 * K) := by positivity
  have hKJ : 4 + 2 * K ≤ J ^ 2 := by dsimp [J]; nlinarith only [hK, sq_nonneg K]
  have hmW := mul_le_mul_of_nonneg_right hW hm
  have hkE : 0 ≤ K * (1 + e ^ 2) := by positivity
  have hpos : 0 ≤ W * (4 * (1 + e ^ 2) + 2 * K * m) := by positivity
  calc
    _ ≤ W * (4 + 2 * K) * (1 + m + e ^ 2) := by
      nlinarith only [hE, hmW, hpos]
    _ ≤ W * (4 + 2 * K) * A ^ 2 := mul_le_mul_of_nonneg_left hA hM
    _ ≤ W * J ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKJ (by linarith only [hW])) (sq_nonneg A)
    _ = _ := by change _ = W * (J * A) ^ 2; ring

private theorem slope_displacement (X : ℝ → Plane) {S R t : ℝ} (hRt : 0 < R + t) :
    backSlope X R t - backSlope X S t =
      (R + t)⁻¹ • (X (-R) - meetingChord X S t (-R)) := by
  conv_lhs => unfold backSlope
  change (R + t)⁻¹ • (X (-R) - X t) - backSlope X S t = _
  conv_rhs =>
    rw [meetingChord, ← sub_sub, smul_sub, smul_smul, show t - -R = R + t by ring,
      inv_mul_cancel₀ hRt.ne', one_smul]

theorem meeting_slope_step {S R t K m : ℝ} (P : MeetingPartition (-S) (-2))
    (Q : MeetingPartition (-1) t) (X : ℝ → Plane) (hS : 8 ≤ S)
    (ht : -(1 / 4) ≤ t) (ht₀ : t ≤ 0) (hR : S / 8 ≤ R) (hK : 1 ≤ K) (hm : 0 ≤ m)
    (hNode : (aroundMeeting P Q).HasNode (-R))
    (hE : meetingExcess P Q X ≤ 2 * m + K * S ^ (7 / 8 : ℝ) * (1 + ‖backSlope X S t‖ ^ 2)) :
    1 + Real.sqrt m + ‖backSlope X R t‖ ≤
      Real.exp (64 * (1 + K) * S ^ (-(1 / 16) : ℝ)) * (1 + Real.sqrt m + ‖backSlope X S t‖) := by
  let J := 4 * (1 + K)
  let A := 1 + Real.sqrt m + ‖backSlope X S t‖
  let B := S ^ (-(1 / 16) : ℝ)
  let E := meetingExcess P Q X
  have hS₀ : 0 < S := by linarith only [hS]
  have hRt : 0 < R + t := by linarith only [hS, hR, ht]
  have hW : 1 ≤ S ^ (7 / 8 : ℝ) := by
    rw [← Real.rpow_zero S]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hS]) (by norm_num)
  have hsq : 2 * E ≤ S ^ (7 / 8 : ℝ) * (J * A) ^ 2 :=
    meeting_excess_square hK hW hm (norm_nonneg _) hE
  have hPowers : (S * B) ^ 2 = S * S ^ (7 / 8 : ℝ) := by
    have h₁ : S * B = S ^ (15 / 16 : ℝ) := by
      dsimp [B]
      rw [show (15 / 16 : ℝ) = 1 + -(1 / 16) by norm_num, Real.rpow_add hS₀, Real.rpow_one]
    have h₂ : S * S ^ (7 / 8 : ℝ) = S ^ (15 / 8 : ℝ) := by
      rw [show (15 / 8 : ℝ) = 1 + 7 / 8 by norm_num, Real.rpow_add hS₀, Real.rpow_one]
    rw [h₁, h₂, ← Real.rpow_natCast, ← Real.rpow_mul hS₀.le]
    norm_num
  have hroot : Real.sqrt (2 * S * E) ≤ S * B * (J * A) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by dsimp [B, J, A]; positivity, ?_⟩
    rw [mul_pow, hPowers]
    calc
      _ = S * (2 * E) := by ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hS₀.le
  have hdelta : ‖backSlope X R t - backSlope X S t‖ ≤ (16 * J * B) * A := by
    rw [slope_displacement X hRt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hRt.le)]
    have hb : (R + t)⁻¹ ≤ 16 / S := by
      rw [inv_eq_one_div, div_le_div_iff₀ hRt hS₀]
      linarith only [hS, hR, ht]
    calc
      _ ≤ (16 / S) * (S * B * (J * A)) := mul_le_mul hb
        ((meeting_deviation P Q X hS ht ht₀ hNode).trans hroot) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [hS₀.ne']
  have htri := norm_add_le (backSlope X R t - backSlope X S t) (backSlope X S t)
  rw [sub_add_cancel] at htri
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (16 * J * B)) hA
  have hEq : 16 * J * B = 64 * (1 + K) * B := by dsimp [J]; ring
  rw [hEq] at hexp
  change _ ≤ Real.exp (64 * (1 + K) * B) * A
  have hprod : A + (16 * J * B) * A ≤ Real.exp (64 * (1 + K) * B) * A := by
    rw [← hEq] at hexp ⊢
    linarith only [hexp]
  dsimp only [A] at hprod hdelta ⊢
  linarith only [htri, hdelta, hprod]

@[expose] def slopeFactor (K : ℝ) : ℝ :=
  3 * Real.exp (64 * (1 + K) / (1 - (8 : ℝ) ^ (-(1 / 16) : ℝ)))

theorem slopeFactor_ge_one {K : ℝ} (hK : 1 ≤ K) : 1 ≤ slopeFactor K := by
  have hr : (8 : ℝ) ^ (-(1 / 16) : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hexp := Real.one_le_exp (div_nonneg (by positivity : 0 ≤ 64 * (1 + K)) (sub_nonneg.mpr hr.le))
  unfold slopeFactor
  linarith only [hexp]

theorem meeting_slope_bound (X : ℝ → Plane) {S₀ t K m : ℝ} (hS₀ : 8 ≤ S₀)
    (hK : 1 ≤ K) (hx : ‖backSlope X S₀ t‖ ≤ 2)
    (step : ∀ (n : ℕ), 0 < n → ∀ S, (8 : ℝ) ^ n < S → S ≤ (8 : ℝ) ^ (n + 1) → S ≤ S₀ →
      1 + Real.sqrt m + ‖backSlope X ((8 : ℝ) ^ n) t‖ ≤
        Real.exp (64 * (1 + K) * S ^ (-(1 / 16) : ℝ)) * (1 + Real.sqrt m + ‖backSlope X S t‖)) :
    ‖backSlope X 8 t‖ ≤ slopeFactor K * (1 + Real.sqrt m) := by
  let c := 64 * (1 + K)
  let r := (8 : ℝ) ^ (-(1 / 16) : ℝ)
  let f (n : ℕ) := r * (1 - r ^ n) / (1 - r)
  let B (S : ℝ) := 1 + Real.sqrt m + ‖backSlope X S t‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hB (S : ℝ) : 0 ≤ B S := by dsimp [B]; positivity
  have hf (n : ℕ) : f (n + 1) = f n + r ^ (n + 1) := by
    dsimp [f]
    rw [pow_succ]
    field_simp [ne_of_gt (sub_pos.mpr hr)]
    ring
  have upper (n : ℕ) : f n ≤ 1 / (1 - r) := by
    apply (div_le_div_iff_of_pos_right (sub_pos.mpr hr)).mpr
    nlinarith only [hr, mul_nonneg hr₀.le (pow_nonneg hr₀.le n)]
  have chain (n : ℕ) (S : ℝ) (hS : 8 ≤ S) (hSn : S ≤ (8 : ℝ) ^ (n + 1)) (hSS : S ≤ S₀) :
      B 8 ≤ Real.exp (c * f n) * B S := by
    induction n generalizing S with
    | zero =>
      have h : S = 8 := le_antisymm (by simpa only [zero_add, pow_one] using hSn) hS
      subst S
      simp only [f, pow_zero, sub_self, mul_zero, zero_div, Real.exp_zero, one_mul, le_refl]
    | succ n ih =>
      have hinc : Real.exp (c * f n) ≤ Real.exp (c * f (n + 1)) := by
        rw [hf]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (pow_nonneg hr₀.le _)) hc)
      by_cases h : S ≤ (8 : ℝ) ^ (n + 1)
      · exact (ih S hS h hSS).trans (mul_le_mul_of_nonneg_right hinc (hB S))
      have hp : (8 : ℝ) ^ (n + 1) < S := lt_of_not_ge h
      have hp₈ : 8 ≤ (8 : ℝ) ^ (n + 1) := by
        simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ 8 by norm_num)
          (show 1 ≤ n + 1 by omega)
      have hs := step (n + 1) (Nat.succ_pos n) S hp hSn hSS
      have hdecay : S ^ (-(1 / 16) : ℝ) ≤ r ^ (n + 1) := by
        apply (Real.rpow_le_rpow_of_nonpos (by positivity) hp.le (by norm_num)).trans_eq
        dsimp [r]
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 8), mul_comm,
          Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 8)]
      have hs' : B ((8 : ℝ) ^ (n + 1)) ≤ Real.exp (c * r ^ (n + 1)) * B S :=
        hs.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hdecay hc)) (hB S))
      calc
        _ ≤ Real.exp (c * f n) * B ((8 : ℝ) ^ (n + 1)) := ih _ hp₈ le_rfl (hp.le.trans hSS)
        _ ≤ Real.exp (c * f n) * (Real.exp (c * r ^ (n + 1)) * B S) :=
          mul_le_mul_of_nonneg_left hs' (Real.exp_nonneg _)
        _ = _ := by rw [← mul_assoc, ← Real.exp_add, hf, ← mul_add]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt S₀ (show (1 : ℝ) < 8 by norm_num)
  have hSn : S₀ ≤ (8 : ℝ) ^ (n + 1) := hn.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  have h1 := chain n S₀ hS₀ hSn le_rfl
  have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (upper n) hc)) (hB S₀)
  have h3 : B S₀ ≤ 3 * (1 + Real.sqrt m) := by dsimp [B]; linarith only [hx, Real.sqrt_nonneg m]
  calc
    _ ≤ B 8 := by dsimp [B]; linarith only [Real.sqrt_nonneg m]
    _ ≤ Real.exp (c * (1 / (1 - r))) * B S₀ := h1.trans h2
    _ ≤ Real.exp (c * (1 / (1 - r))) * (3 * (1 + Real.sqrt m)) :=
      mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
    _ = _ := by rw [mul_one_div]; dsimp [slopeFactor, c, r]; ring

end

end KPZ.MeetingPartition
