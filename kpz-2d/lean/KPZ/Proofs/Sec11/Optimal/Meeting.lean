module

public import KPZ.Statements.Sec11.Optimal
import KPZ.Proofs.Sec11.Optimal.MeetingBlocks
import KPZ.Proofs.Sec11.Optimal.MeetingCalibration
import KPZ.Proofs.Sec11.Optimal.MeetingSlope
import Mathlib.Tactic.Linarith

/-! # Paths through a meeting interval (Lemma 11.11) -/

namespace KPZ

open MeetingPartition

private theorem one_le_duration_power {S : ℝ} (hS : 8 ≤ S) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ S ^ a := by
  rw [← Real.rpow_zero S]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hS]) ha

private theorem duration_eight_le_pow {n : ℕ} (hn : 0 < n) : 8 ≤ (8 : ℝ) ^ n := by
  simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ 8 by norm_num) hn

private theorem start_slope_le {X : ℝ → Plane} {S t : ℝ} (hS : 8 ≤ S) (ht : -(1 / 4) ≤ t)
    (hy : ‖X (-S)‖ ≤ S) (hx : ‖X t‖ ≤ 1) : ‖backSlope X S t‖ ≤ 2 := by
  have hp : 0 < S + t := by linarith only [hS, ht]
  rw [backSlope, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le),
    mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hp).mpr
  linarith only [norm_sub_le (X (-S)) (X t), hy, hx, hS, ht]

private noncomputable def terminalRadius (K M : ℝ) : ℝ :=
  1 + 8 * M + 8 * (4 * (1 + K)) * (1 + M)

private noncomputable def terminalLoss (D K M : ℝ) : ℝ :=
  20 * (1 + 2 * M ^ 2) + 32 * D * (7 + 2 * M + 4 * (4 * (1 + K)) * (1 + M))

private theorem terminal_bounds {L : Landscape} {t D K M m z : ℝ}
    (P : MeetingPartition (-8) (-2)) (Q : MeetingPartition (-1) t) (X : ℝ → Plane)
    (ht : -(1 / 4) ≤ t) (ht₀ : t ≤ 0) (hx : ‖X t‖ ≤ 1)
    (hD : 1 ≤ D) (hK : 1 ≤ K) (hM : 1 ≤ M) (hm : 0 ≤ m)
    (hs : ‖backSlope X 8 t‖ ≤ M * (1 + Real.sqrt m))
    (hE : meetingExcess P Q X ≤ 2 * m + K * (8 : ℝ) ^ (7 / 8 : ℝ) * (1 + ‖backSlope X 8 t‖ ^ 2))
    (hG : meetingExcess P Q X + z ≤
      landscapeGain L (-2) (-1) middlePartition.lt (X (-2)) (X (-1)) +
        20 * (1 + ‖backSlope X 8 t‖ ^ 2) + 2 * D * (8 : ℝ) ^ (7 / 8 : ℝ) *
          (7 + 2 * ‖backSlope X 8 t‖ + 4 * Real.sqrt (meetingExcess P Q X / (8 : ℝ) ^ (7 / 8 : ℝ)))) :
    ‖X (-2)‖ ≤ terminalRadius K M * (1 + Real.sqrt m) ∧
      ‖X (-1)‖ ≤ terminalRadius K M * (1 + Real.sqrt m) ∧
      z - terminalLoss D K M * (1 + m) ≤
        landscapeGain L (-2) (-1) middlePartition.lt (X (-2)) (X (-1)) := by
  let E := meetingExcess P Q X
  let e := ‖backSlope X 8 t‖
  let W := (8 : ℝ) ^ (7 / 8 : ℝ)
  let A := 1 + Real.sqrt m
  let J := 4 * (1 + K)
  let B := J * (A + e)
  let H := 7 + 2 * e + 4 * Real.sqrt (E / W)
  let H₀ := 7 + 2 * M + 4 * J * (1 + M)
  have hE₀ : 0 ≤ E := (aroundMeeting P Q).energy_nonneg _
  have hW : 1 ≤ W := one_le_duration_power le_rfl (by norm_num)
  have hW₀ : 0 < W := by linarith only [hW]
  have hW₈ : W ≤ 8 := by
    change (8 : ℝ) ^ (7 / 8 : ℝ) ≤ 8
    calc
      _ ≤ (8 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one 8
  have he : 0 ≤ e := norm_nonneg _
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hA : 1 ≤ A := by dsimp [A]; linarith only [Real.sqrt_nonneg m]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsq : 2 * E ≤ W * B ^ 2 := meeting_excess_square hK hW hm he hE
  have hroot : Real.sqrt (2 * 8 * E) ≤ 8 * B := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h := mul_le_mul_of_nonneg_right hW₈ (sq_nonneg B)
    nlinarith only [hsq, h]
  have hq : Real.sqrt (E / W) ≤ B := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hB, (div_le_iff₀ hW₀).mpr ?_⟩
    nlinarith only [hsq, hE₀]
  have hB' : B ≤ J * (1 + M) * A := by
    have h' : A + e ≤ (1 + M) * A := by linarith only [hs]
    calc
      _ ≤ J * ((1 + M) * A) := mul_le_mul_of_nonneg_left h' hJ
      _ = _ := by ring
  have hn (u : ℝ) (hu : (aroundMeeting P Q).HasNode u) : ‖X u‖ ≤ terminalRadius K M * A := by
    have hc := chord_norm X ht₀ ((aroundMeeting P Q).node_mem hu).1 ((aroundMeeting P Q).node_mem hu).2 hx
    have hd := (meeting_deviation P Q X le_rfl ht ht₀ hu).trans hroot
    have htri := norm_add_le (X u - meetingChord X 8 t u) (meetingChord X 8 t u)
    rw [sub_add_cancel] at htri
    change _ ≤ (1 + 8 * M + 8 * J * (1 + M)) * A
    linarith only [hc, hd, htri, hs, hB', hA]
  refine ⟨hn _ (Or.inl P.last), hn _ (Or.inr (Or.inr Q.first)), ?_⟩
  have hsquare : A ^ 2 ≤ 2 * (1 + m) := by
    dsimp [A]
    nlinarith only [Real.sq_sqrt hm, sq_nonneg (Real.sqrt m - 1)]
  have hA' : A ≤ 2 * (1 + m) := by
    dsimp [A]
    nlinarith only [Real.sq_sqrt hm, sq_nonneg (Real.sqrt m - 1), hm]
  have he' : e ^ 2 ≤ 2 * M ^ 2 * (1 + m) := by
    calc
      _ ≤ (M * A) ^ 2 := by gcongr
      _ = M ^ 2 * A ^ 2 := mul_pow ..
      _ ≤ M ^ 2 * (2 * (1 + m)) := mul_le_mul_of_nonneg_left hsquare (sq_nonneg M)
      _ = _ := by ring
  have hH : H ≤ H₀ * A := by
    change 7 + 2 * e + 4 * Real.sqrt (E / W) ≤ (7 + 2 * M + 4 * J * (1 + M)) * A
    linarith only [hA, hs, hq.trans hB']
  have hH₀ : 0 ≤ H₀ := by dsimp [H₀]; positivity
  have hH' : H ≤ H₀ * (2 * (1 + m)) := hH.trans (mul_le_mul_of_nonneg_left hA' hH₀)
  have htail : 2 * D * W * H ≤ 32 * D * H₀ * (1 + m) := by
    have hHnonneg : 0 ≤ H := by dsimp [H]; positivity
    calc
      _ ≤ (16 * D) * H := by
        apply mul_le_mul_of_nonneg_right _ hHnonneg
        linarith only [mul_le_mul_of_nonneg_left hW₈ (by positivity : 0 ≤ 2 * D)]
      _ ≤ (16 * D) * (H₀ * (2 * (1 + m))) := mul_le_mul_of_nonneg_left hH' (by positivity)
      _ = _ := by ring
  have hcost : 20 * (1 + e ^ 2) ≤ 20 * (1 + 2 * M ^ 2) * (1 + m) :=
    by nlinarith only [he', hm]
  change z - (20 * (1 + 2 * M ^ 2) + 32 * D * H₀) * (1 + m) ≤ _
  change E + z ≤ _ + 20 * (1 + e ^ 2) + 2 * D * W * H at hG
  linarith only [hG, htail, hcost, hE₀]

private theorem absorb_terminal_radius {B z ζ C : ℝ} (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hB' : 2 * B ≤ C) (hz : C ≤ z) (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ 1 / (200 * C)) :
    B * (1 + Real.sqrt (ζ * z)) ≤ z ^ (4 : ℕ) := by
  have hz₁ : 1 ≤ z := hC.trans hz
  have hp : 0 < 200 * C := by positivity
  have hζ' := (le_div_iff₀ hp).mp hζ
  have hζ₁ : ζ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hC hζ₀
    linarith only [h, hζ']
  have hroot : Real.sqrt (ζ * z) ≤ z := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith only [hz₁], (mul_le_mul_of_nonneg_right hζ₁ (by linarith only [hz₁])).trans
      (by nlinarith only [hz₁, sq_nonneg (z - 1)])⟩
  calc
    _ ≤ B * (2 * z) := mul_le_mul_of_nonneg_left (by linarith only [hroot, hz₁]) hB
    _ ≤ z * z := by
      rw [← mul_assoc, mul_comm B 2]
      exact mul_le_mul_of_nonneg_right (hB'.trans hz) (by linarith only [hz₁])
    _ ≤ _ := by
      rw [← pow_two, show z ^ (4 : ℕ) = z ^ 2 * z ^ 2 by ring]
      exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [hz₁, sq_nonneg (z - 1)])

private theorem absorb_terminal_loss {B z ζ C : ℝ} (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hB' : 200 * B ≤ C) (hz : C ≤ z) (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ 1 / (200 * C)) :
    B * (1 + ζ * z) ≤ z / 100 := by
  have hp : 0 < 200 * C := by positivity
  have hζ' := (le_div_iff₀ hp).mp hζ
  have hBC : B ≤ C := by linarith only [hB, hB']
  have h1 := mul_le_mul_of_nonneg_left hBC hζ₀
  have h2 : B * ζ ≤ 1 / 200 := by linarith only [hζ', h1]
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith only [hC, hz] : 0 ≤ z)
  linarith only [hB', hz, h3]

public theorem isGoodScaleAt_of_meeting_interval_of_block_bounds_holds :
    isGoodScaleAt_of_meeting_interval_of_block_bounds.Stmt := by
  intro δ cStar U hδ hδc hc hU
  let α := δ / (4 + 4 * cStar)
  have hα : α ≤ 1 / 8 := by
    apply (div_le_iff₀ (by linarith only [hδ, hδc] : 0 < 4 + 4 * cStar)).mpr
    linarith only [hc, hδc]
  let R := (8 : ℝ) ^ (3 / 4 : ℝ)
  let r := (8 : ℝ) ^ (-(δ / 2))
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr₀ : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hδ])
  let Dleft := U * R / (R - 1)
  let Dright := U / (1 - r)
  have hDl : 0 ≤ Dleft := by dsimp [Dleft]; positivity
  have hDr : 0 ≤ Dright := by dsimp [Dright]; positivity
  let D := 1 + U + Dleft + Dright
  have hD : 1 ≤ D := by dsimp [D]; linarith only [hU, hDl, hDr]
  let K := excessConstant D
  have hK : 1 ≤ K := excessConstant_ge_one hD
  let M := slopeFactor K
  have hM : 1 ≤ M := slopeFactor_ge_one hK
  let B := terminalRadius K M
  let F := terminalLoss D K M
  have hB : 0 ≤ B := by dsimp [B, terminalRadius]; positivity
  have hF : 0 ≤ F := by dsimp [F, terminalLoss]; positivity
  let C := 1 + 2 * B + 200 * F
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hB, hF]
  refine ⟨C, hC, ?_⟩
  intro L k₀ ζ z hζ hζ' hz compose meet blocks
  have hm : 0 ≤ ζ * z := mul_nonneg hζ.le (by linarith only [hC, hz])
  unfold IsMeetingInterval at meet
  rw [show (-2 : ℝ) + 1 = -1 by norm_num] at meet
  obtain ⟨_, hzero, hmax, hmeet⟩ := meet
  let p (a b : ℝ) (hab : a < b) (w : ℝ) : Prop :=
    ∀ x y, |landscapeGain L a b hab x y| ≤ w * (1 + ‖x‖ + ‖y‖) ^ α
  have first (s : ℝ) (hs : s < -2) (hs₈ : -8 ≤ s) : p s (-2) hs U := by
    have hb := blocks 0 (by omega) s (-2) hs hs₈ le_rfl
    simpa only [Int.cast_zero, mul_zero, zero_div, max_self, Real.rpow_zero, mul_one] using hb
  have left (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : s < -(8 : ℝ) ^ n)
      (hs' : -(8 : ℝ) ^ (n + 1) ≤ s) : p s (-(8 : ℝ) ^ n) hs (U * R ^ n) := by
    have hk : (n : ℤ) ≠ 0 := by omega
    have hk' : (n : ℤ) ≠ -(k₀ : ℤ) - 1 := by omega
    have hb := blocks (n : ℤ) (by omega)
    simp only [ite_eq_right hk, ite_eq_right hk', ← Int.natCast_succ, zpow_natCast,
      Int.cast_natCast] at hb
    have hmax' : max (3 * (n : ℝ) / 4) (δ * n / 2) = (3 / 4 : ℝ) * n := by
      rw [max_eq_left (by nlinarith only [mul_nonneg (show 0 ≤ 3 / 4 - δ / 2 by
        linarith only [hc, hδc]) (Nat.cast_nonneg (α := ℝ) n)])]
      ring
    have hR' : R ^ n = (8 : ℝ) ^ ((3 / 4 : ℝ) * n) :=
      (Real.rpow_mul_natCast (by norm_num) _ _).symm
    change ∀ x y, _ ≤ U * R ^ n * (1 + ‖x‖ + ‖y‖) ^ α
    rw [hR']
    simpa only [hmax'] using hb s (-(8 : ℝ) ^ n) hs hs' le_rfl
  have right_weight (n : ℕ) :
      (8 : ℝ) ^ max (3 * (-(n : ℝ) - 1) / 4) (δ * (-(n : ℝ) - 1) / 2) = r ^ (n + 1) := by
    have hmax' : 3 * (-(n : ℝ) - 1) / 4 ≤ δ * (-(n : ℝ) - 1) / 2 := by
      nlinarith only [hc, hδc, mul_nonneg (show 0 ≤ 3 / 4 - δ / 2 by linarith only [hc, hδc])
        (Nat.cast_nonneg (α := ℝ) n)]
    rw [max_eq_right hmax', ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 8) (-(δ / 2))]
    push_cast
    congr 1
    ring
  have right (n : ℕ) (hn : n < k₀) (t : ℝ) (ht : rightCut n < t) (ht' : t ≤ rightCut (n + 1)) :
      p (rightCut n) t ht (U * r ^ (n + 1)) := by
    have hk : -(n : ℤ) - 1 ≠ 0 := by omega
    have hk' : -(n : ℤ) - 1 ≠ -(k₀ : ℤ) - 1 := by omega
    have hb := blocks (-(n : ℤ) - 1) (by omega)
    simp only [ite_eq_right hk, ite_eq_right hk', sub_add_cancel, Int.cast_sub, Int.cast_neg,
      Int.cast_natCast, Int.cast_one, right_weight] at hb
    have he : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by omega
    exact hb (rightCut n) t ht le_rfl (by simpa only [rightCut, ← he] using ht')
  have final (t : ℝ) (ht : rightCut k₀ < t) (ht' : t ≤ 0) :
      p (rightCut k₀) t ht (U * r ^ (k₀ + 1)) := by
    have hk : -(k₀ : ℤ) - 1 ≠ 0 := by omega
    have hb := blocks (-(k₀ : ℤ) - 1) le_rfl
    simp only [ite_eq_right hk, eq_self, ite_true, Int.cast_sub, Int.cast_neg,
      Int.cast_natCast, Int.cast_one, right_weight] at hb
    exact hb (rightCut k₀) t ht le_rfl ht'
  have mass_bound {S : ℝ} (hS : 8 ≤ S) (l q : ℝ)
      (hl : l ≤ (U + Dleft) * S ^ (3 / 4 : ℝ)) (hq : q ≤ Dright) :
      l + q ≤ D * S ^ (3 / 4 : ℝ) := by
    have hpos := one_le_duration_power hS (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h := mul_le_mul_of_nonneg_left hpos hDr
    dsimp [D]
    nlinarith only [hl, hq, h, hpos]
  have through (s t : ℝ) (hst : s < t) (X : Path) (hs : s ≤ -8) (hy : ‖X s‖ ≤ -s)
      (ht : -(1 / 4) ≤ t) (ht₀ : t ≤ 0) (hx : ‖X t‖ ≤ 1) (hX : IsOptimalPath L s t hst X) :
      IsOptimalPath L (-2) (-1) middlePartition.lt X ∧
        ‖X (-2)‖ ≤ z ^ (4 : ℕ) ∧ ‖X (-1)‖ ≤ z ^ (4 : ℕ) ∧
        (99 / 100 : ℝ) * z ≤ landscapeGain L (-2) (-1) middlePartition.lt (X (-2)) (X (-1)) := by
    obtain ⟨V, hV⟩ := optimal_path_calibration hX
    have ht' : rightCut 0 < t := by
      change -(8 : ℝ) ^ (-(0 : ℤ)) < t
      norm_num
      linarith only [ht]
    obtain ⟨Q, hQ, hQm⟩ := rightPartition (p := p) (U := U) (r := r) (by linarith only [hU])
      hr₀.le hr right final ht₀ (Nat.zero_le k₀) ht'
    have hQm' : Q.mass ≤ Dright := by
      apply hQm.trans
      dsimp [Dright]
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr.le)
      rw [pow_one]
      exact mul_le_of_le_one_right (by linarith only [hU]) hr.le
    have compare {S : ℝ} (hS : 8 ≤ S) (hS' : S ≤ -s) (P : MeetingPartition (-S) (-2))
        (hP : P.AllEdges p) (hPm : P.mass + Q.mass ≤ D * S ^ (3 / 4 : ℝ)) := by
      have hs' : s ≤ -S := by linarith only [hS']
      have hOpt := (aroundMeeting P Q).value_eq_sub V
        (fun a b hab ha hb => hV a b hab (hs'.trans ha) hb)
      rw [← hV (-S) t (aroundMeeting P Q).lt hs' le_rfl] at hOpt
      exact meeting_comparison P Q X hS ht ht₀ hx hα hP hQ hPm compose hOpt hzero hmax
    let S₀ := -s
    have hS₀ : 8 ≤ S₀ := by dsimp [S₀]; linarith only [hs]
    have hstart : ‖backSlope X S₀ t‖ ≤ 2 := start_slope_le hS₀ ht (by simpa only [S₀, neg_neg] using hy) hx
    have hSlope : ‖backSlope X 8 t‖ ≤ M * (1 + Real.sqrt (ζ * z)) := by
      apply meeting_slope_bound X hS₀ hK hstart
      intro n hn S hnS hSbig hSs
      have hS : 8 ≤ S := (duration_eight_le_pow hn).trans hnS.le
      obtain ⟨P, hp, hmP, hNode⟩ := leftPartition (U := U) (R := R) (by linarith only [hU])
        hR first left hn hnS hSbig
      have hpow : R ^ n ≤ S ^ (3 / 4 : ℝ) := by
        change ((8 : ℝ) ^ (3 / 4 : ℝ)) ^ n ≤ _
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 8), mul_comm,
          Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 8)]
        exact Real.rpow_le_rpow (by positivity) hnS.le (by norm_num)
      have hmP' := hmP.trans (mul_le_mul_of_nonneg_left hpow hDl)
      have hmP'' : P.mass ≤ (U + Dleft) * S ^ (3 / 4 : ℝ) := by
        linarith only [hmP', mul_nonneg (show 0 ≤ U by linarith only [hU])
          (show 0 ≤ S ^ (3 / 4 : ℝ) by positivity)]
      have hcmp := (compare hS hSs P hp (mass_bound hS _ _ hmP'' hQm')).1
      have hE := absorb_excess hD ((aroundMeeting P Q).energy_nonneg _)
        (one_le_duration_power hS (by norm_num : (0 : ℝ) ≤ 7 / 8)) hcmp
      exact meeting_slope_step P Q X hS ht ht₀ (by rw [pow_succ] at hSbig; linarith only [hSbig])
        hK hm (Or.inl hNode) hE
    let P : MeetingPartition (-8) (-2) := .edge (by norm_num) U (by linarith only [hU])
    have hPM : P.mass ≤ (U + Dleft) * (8 : ℝ) ^ (3 / 4 : ℝ) := by
      change U ≤ _
      have h := mul_le_mul_of_nonneg_left (one_le_duration_power (show (8 : ℝ) ≤ 8 from le_rfl)
        (by norm_num : (0 : ℝ) ≤ 3 / 4)) (show 0 ≤ U + Dleft by positivity)
      linarith only [h, hDl]
    have hcmp := compare le_rfl hS₀ P (first _ _ le_rfl) (mass_bound le_rfl _ _ hPM hQm')
    have hE := absorb_excess hD ((aroundMeeting P Q).energy_nonneg _)
      (one_le_duration_power le_rfl (by norm_num : (0 : ℝ) ≤ 7 / 8)) hcmp.1
    obtain ⟨h₂, h₁, hGain⟩ := terminal_bounds P Q X ht ht₀ hx hD hK hM hm hSlope hE hcmp.2
    have hRadius := absorb_terminal_radius hB hC (show 2 * B ≤ C by dsimp [C]; linarith only [hF])
      hz hζ.le hζ'
    have hLoss := absorb_terminal_loss hF hC (show 200 * F ≤ C by dsimp [C]; linarith only [hB])
      hz hζ.le hζ'
    refine ⟨optimal_of_calibration middlePartition.lt V (fun u v huv hu hv =>
      hV u v huv (by linarith only [hs, hu]) (by linarith only [ht, hv])),
      h₂.trans hRadius, h₁.trans hRadius, ?_⟩
    linarith only [hGain, hLoss]
  intro s t s' t' hst hst' X Y hs hs' ht ht' hX hY
  simp only [IsAllowedStart, IsAllowedEnd, mul_one, div_one, Real.sqrt_one, zero_sub] at hs hs' ht ht'
  obtain ⟨hX', hX₂, hX₁, hGX⟩ := through s t hst X hs.1 hs.2 ht.1 ht.2.1 ht.2.2 hX
  obtain ⟨hY', hY₂, hY₁, hGY⟩ := through s' t' hst' Y hs'.1 hs'.2 ht'.1 ht'.2.1 ht'.2.2 hY
  have h := hmeet X Y hX' hY' (by
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact ⟨hX₂, hY₂⟩
    · exact ⟨hX₁, hY₁⟩) hGX hGY
  simpa only [mul_one, zero_sub] using h

end KPZ
