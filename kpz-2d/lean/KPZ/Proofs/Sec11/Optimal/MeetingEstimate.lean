module

public import KPZ.Proofs.Sec11.Optimal.MeetingGeometry
import Mathlib.Tactic.Linarith

/-! # Excess energy and gain at a meeting interval -/

namespace KPZ.MeetingPartition

public noncomputable section

@[expose] def meetingExcess {S t : ℝ} (P : MeetingPartition (-S) (-2))
    (Q : MeetingPartition (-1) t) (X : ℝ → Plane) : ℝ :=
  (aroundMeeting P Q).energy (fun u => X u - meetingChord X S t u)

theorem meeting_deviation {S t : ℝ} (P : MeetingPartition (-S) (-2))
    (Q : MeetingPartition (-1) t) (X : ℝ → Plane) (hS : 8 ≤ S)
    (ht : -(1 / 4) ≤ t) (ht₀ : t ≤ 0) {u : ℝ} (hu : (aroundMeeting P Q).HasNode u) :
    ‖X u - meetingChord X S t u‖ ≤ Real.sqrt (2 * S * meetingExcess P Q X) := by
  have h := (aroundMeeting P Q).displacement_le (fun u => X u - meetingChord X S t u) hu
  rw [chord_start X (by linarith only [hS, ht] : 0 < S + t), sub_self, sub_zero] at h
  apply h.trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_right (by linarith only [(aroundMeeting P Q).node_mem hu |>.2, ht₀])
    ((aroundMeeting P Q).energy_nonneg _)

private theorem gain_abs_le {a b : ℝ} (P : MeetingPartition a b) {L : Landscape} (X : ℝ → Plane)
    {α H : ℝ} (hB : P.AllEdges (fun a b hab w => ∀ x y,
      |landscapeGain L a b hab x y| ≤ w * (1 + ‖x‖ + ‖y‖) ^ α))
    (nodes : ∀ a b : ℝ, P.HasNode a → P.HasNode b → (1 + ‖X a‖ + ‖X b‖) ^ α ≤ H) :
    |P.gain L X| ≤ P.mass * H := by
  have hplus := P.sum_le (f := fun a b hab _ => landscapeGain L a b hab (X a) (X b))
    (g := fun _ _ _ w => w * H) (P.all_mono hB fun a b hab w ha hb hw h =>
      (le_abs_self _).trans ((h (X a) (X b)).trans (mul_le_mul_of_nonneg_left (nodes a b ha hb) hw)))
  have hminus := P.sum_le (f := fun _ _ _ w => w * (-H))
    (g := fun a b hab _ => landscapeGain L a b hab (X a) (X b)) (P.all_mono hB
      fun a b hab w ha hb hw h => by
        rw [mul_neg]
        exact neg_le_of_abs_le ((h (X a) (X b)).trans (mul_le_mul_of_nonneg_left (nodes a b ha hb) hw)))
  rw [P.sum_mul] at hplus hminus
  exact abs_le.mpr ⟨by simpa only [mass, gain, mul_neg] using hminus, hplus⟩

private theorem energy_sub_eq_residual_sub {S t : ℝ} (P : MeetingPartition (-S) (-2))
    (Q : MeetingPartition (-1) t) (X : ℝ → Plane) (hS : 8 ≤ S) (ht : -(1 / 4) ≤ t) :
    (aroundMeeting P Q).energy X - (aroundMeeting P Q).energy (meetingTrial X S t) =
      meetingExcess P Q X - (aroundMeeting P Q).energy (fun u => meetingTrial X S t u - meetingChord X S t u) := by
  let A := aroundMeeting P Q
  have hX := A.affine_energy (-backSlope X S t) X (meetingChord X S t)
    (fun u v _ _ => chord_inc X S t u v)
  have hY := A.affine_energy (-backSlope X S t) (meetingTrial X S t) (meetingChord X S t)
    (fun u v _ _ => chord_inc X S t u v)
  rw [trial_start X hS, trial_end X ht] at hY
  change A.energy X - A.energy (meetingTrial X S t) =
    A.energy (fun u => X u - meetingChord X S t u) -
      A.energy (fun u => meetingTrial X S t u - meetingChord X S t u)
  linarith only [hX, hY]

private theorem scaled_power_le {S H A α : ℝ} (hS : 0 ≤ S) (hH : 1 ≤ H) (hA : 1 ≤ A)
    (hα' : α ≤ 1 / 8) (h : A ≤ S * H) :
    A ^ α ≤ S ^ (1 / 8 : ℝ) * H := by
  calc
    _ ≤ A ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA hα'
    _ ≤ (S * H) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by linarith only [hA]) h (by norm_num)
    _ = S ^ (1 / 8 : ℝ) * H ^ (1 / 8 : ℝ) := Real.mul_rpow hS (by linarith only [hH])
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      calc
        _ ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
        _ = _ := Real.rpow_one H) (Real.rpow_nonneg hS _)

/-- Compare the original path with the trial through the origin. The second bound keeps the
meeting gain on the same side of the inequality as the excess energy. -/
theorem meeting_comparison {L : Landscape} {S t D α ζ z : ℝ}
    (P : MeetingPartition (-S) (-2)) (Q : MeetingPartition (-1) t) (X : ℝ → Plane)
    (hS : 8 ≤ S) (ht : -(1 / 4) ≤ t) (ht₀ : t ≤ 0) (hx : ‖X t‖ ≤ 1)
    (hα' : α ≤ 1 / 8)
    (hP : P.AllEdges (fun a b hab w => ∀ x y,
      |landscapeGain L a b hab x y| ≤ w * (1 + ‖x‖ + ‖y‖) ^ α))
    (hQ : Q.AllEdges (fun a b hab w => ∀ x y,
      |landscapeGain L a b hab x y| ≤ w * (1 + ‖x‖ + ‖y‖) ^ α))
    (hMass : P.mass + Q.mass ≤ D * S ^ (3 / 4 : ℝ))
    (compose : ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut)
    (hOpt : (aroundMeeting P Q).value L X =
      landscapeValue L (-S) t (aroundMeeting P Q).lt (X (-S)) (X t))
    (hzero : z ≤ landscapeGain L (-2) (-1) middlePartition.lt 0 0)
    (hmax : ∀ x y, landscapeGain L (-2) (-1) middlePartition.lt x y ≤
      (1 + ζ) * z + (1 + ‖x‖ + ‖y‖) ^ α) :
    let E := meetingExcess P Q X
    let e := ‖backSlope X S t‖
    let W := S ^ (7 / 8 : ℝ)
    let H := 7 + 2 * e + 4 * Real.sqrt (E / W)
    E ≤ ζ * z + 20 * (1 + e ^ 2) + (2 * D + 1) * W * H ∧
      E + z ≤ landscapeGain L (-2) (-1) middlePartition.lt (X (-2)) (X (-1)) +
        20 * (1 + e ^ 2) + 2 * D * W * H := by
  dsimp only
  let A := aroundMeeting P Q
  let Y := meetingTrial X S t
  let E := meetingExcess P Q X
  let e := ‖backSlope X S t‖
  let W := S ^ (7 / 8 : ℝ)
  let H := 7 + 2 * e + 4 * Real.sqrt (E / W)
  have hE : 0 ≤ E := A.energy_nonneg _
  have he : 0 ≤ e := norm_nonneg _
  have hS₀ : 0 < S := by linarith only [hS]
  have hw : 0 < W := Real.rpow_pos_of_pos hS₀ _
  have hW : W ≤ S := by
    change S ^ (7 / 8 : ℝ) ≤ S
    calc
      _ ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hS]) (by norm_num)
      _ = S := Real.rpow_one S
  have hH : 1 ≤ H := by dsimp [H]; linarith only [he, Real.sqrt_nonneg (E / W)]
  have hroot : Real.sqrt (2 * S * E) ≤ 2 * S * Real.sqrt (E / W) := by
    have hq : 0 ≤ E / W := div_nonneg hE hw.le
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hq]
    have hwe := mul_le_mul_of_nonneg_left hW (mul_nonneg (by positivity : 0 ≤ 2 * S) hE)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hw).mpr
    nlinarith only [hwe, mul_nonneg (sq_nonneg S) hE]
  have nodeX (u : ℝ) (hu : A.HasNode u) : ‖X u‖ ≤ 1 + S * e + 2 * S * Real.sqrt (E / W) := by
    have htri := norm_add_le (X u - meetingChord X S t u) (meetingChord X S t u)
    rw [sub_add_cancel] at htri
    have hch := chord_norm X ht₀ (A.node_mem hu).1 (A.node_mem hu).2 hx
    have hdev := (meeting_deviation P Q X hS ht ht₀ hu).trans hroot
    linarith only [htri, hch, hdev]
  have nodeY (u : ℝ) (hu : A.HasNode u) : ‖Y u‖ ≤ 1 + S * e + 2 * S * Real.sqrt (E / W) := by
    have hend : ‖X (-S)‖ ≤ 1 + S * e := by
      have h := chord_norm X ht₀ le_rfl (by linarith only [hS, ht] : -S ≤ t) hx
      rwa [chord_start X (by linarith only [hS, ht] : 0 < S + t)] at h
    have hextra : 0 ≤ 2 * S * Real.sqrt (E / W) := by positivity
    have hse : 0 ≤ S * e := mul_nonneg hS₀.le he
    change P.HasNode u ∨ middlePartition.HasNode u ∨ Q.HasNode u at hu
    rcases hu with hp | hm | hq
    · have h := trial_norm_left X (t := t) hS (P.node_mem hp).1 (P.node_mem hp).2
      linarith only [h, hend, hextra]
    · change u = -2 ∨ u = -1 at hm
      rcases hm with rfl | rfl
      · change ‖meetingTrial X S t (-2)‖ ≤ _
        rw [trial_left_zero, norm_zero]
        linarith only [hse, hextra]
      · change ‖meetingTrial X S t (-1)‖ ≤ _
        rw [trial_right_zero, norm_zero]
        linarith only [hse, hextra]
    · have h := trial_norm_right X (S := S) ht (Q.node_mem hq).1 (Q.node_mem hq).2
      linarith only [h, hx, hse, hextra]
  have spatial (Z : ℝ → Plane)
      (hZ : ∀ u, A.HasNode u → ‖Z u‖ ≤ 1 + S * e + 2 * S * Real.sqrt (E / W))
      (u v : ℝ) (hu : A.HasNode u) (hv : A.HasNode v) :
      (1 + ‖Z u‖ + ‖Z v‖) ^ α ≤ S ^ (1 / 8 : ℝ) * H := by
    apply scaled_power_le hS₀.le hH (by linarith only [norm_nonneg (Z u), norm_nonneg (Z v) ]) hα'
    dsimp [H]
    nlinarith only [hZ u hu, hZ v hv, hS]
  let B := S ^ (1 / 8 : ℝ) * H
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have pX := gain_abs_le P X hP (fun u v hu hv => spatial X nodeX u v (Or.inl hu) (Or.inl hv))
  have qX := gain_abs_le Q X hQ (fun u v hu hv => spatial X nodeX u v (Or.inr (Or.inr hu)) (Or.inr (Or.inr hv)))
  have pY := gain_abs_le P Y hP (fun u v hu hv => spatial Y nodeY u v (Or.inl hu) (Or.inl hv))
  have qY := gain_abs_le Q Y hQ (fun u v hu hv => spatial Y nodeY u v (Or.inr (Or.inr hu)) (Or.inr (Or.inr hv)))
  have hsum : (P.mass + Q.mass) * B ≤ D * W * H := by
    apply (mul_le_mul_of_nonneg_right hMass hB).trans_eq
    change D * S ^ (3 / 4 : ℝ) * (S ^ (1 / 8 : ℝ) * H) = _
    rw [mul_assoc, ← mul_assoc (S ^ (3 / 4 : ℝ)), ← Real.rpow_add hS₀]
    norm_num [W, mul_assoc]
  have hBW : B ≤ W * H := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hS]) (by norm_num)) (by linarith only [hH])
  have hValue := A.value_le Y compose
  have hYs : Y (-S) = X (-S) := trial_start X hS
  have hYt : Y t = X t := trial_end X ht
  rw [hYs, hYt, ← hOpt] at hValue
  rw [A.value_eq_gain_sub_energy, A.value_eq_gain_sub_energy] at hValue
  have hDiff := energy_sub_eq_residual_sub P Q X hS ht
  have hTrial := trial_residual_energy P Q X hS ht ht₀ hx
  change P.gain L Y + (landscapeGain L (-2) (-1) middlePartition.lt (Y (-2)) (Y (-1)) + Q.gain L Y) -
      A.energy Y ≤ P.gain L X +
        (landscapeGain L (-2) (-1) middlePartition.lt (X (-2)) (X (-1)) + Q.gain L X) - A.energy X at hValue
  have hY₂ : Y (-2) = 0 := trial_left_zero X S t
  have hY₁ : Y (-1) = 0 := trial_right_zero X S t
  rw [hY₂, hY₁] at hValue
  have hmain : E + z ≤ landscapeGain L (-2) (-1) middlePartition.lt (X (-2)) (X (-1)) +
      20 * (1 + e ^ 2) + 2 * D * W * H := by
    nlinarith only [hValue, hDiff, hTrial, hzero, (abs_le.mp pX).2, (abs_le.mp qX).2,
      (abs_le.mp pY).1, (abs_le.mp qY).1, hsum]
  have hsp := spatial X nodeX (-2) (-1) (Or.inl P.last) (Or.inr (Or.inr Q.first))
  have hmiddle := hmax (X (-2)) (X (-1))
  exact ⟨by nlinarith only [hmain, hmiddle, hsp, hBW], hmain⟩

/-- The coefficient of the excess energy after absorbing the spatial growth term. -/
@[expose] def excessConstant (D : ℝ) : ℝ :=
  2 * (20 + 8 * (2 * D + 1) + 8 * (2 * D + 1) ^ 2)

theorem excessConstant_ge_one {D : ℝ} (hD : 1 ≤ D) : 1 ≤ excessConstant D := by
  unfold excessConstant
  nlinarith only [hD, sq_nonneg (2 * D + 1)]

theorem absorb_excess {D E W e m : ℝ} (hD : 1 ≤ D) (hE : 0 ≤ E) (hw : 1 ≤ W)
    (h : E ≤ m + 20 * (1 + e ^ 2) + (2 * D + 1) * W * (7 + 2 * e + 4 * Real.sqrt (E / W))) :
    E ≤ 2 * m + excessConstant D * W * (1 + e ^ 2) := by
  let A := 2 * D + 1
  let q := E / W
  let u := Real.sqrt q
  have hw₀ : 0 < W := by linarith only [hw]
  have hA : 0 ≤ A := by dsimp [A]; linarith only [hD]
  have hu : u ^ 2 = q := Real.sq_sqrt (div_nonneg hE hw₀.le)
  have hscaled : q ≤ m / W + 20 * (1 + e ^ 2) + A * (7 + 2 * e + 4 * u) := by
    apply (div_le_iff₀ hw₀).mpr
    have h' := mul_le_mul_of_nonneg_left hw (show 0 ≤ 20 * (1 + e ^ 2) by positivity)
    have hm : m / W * W = m := div_mul_cancel₀ _ hw₀.ne'
    change E ≤ (m / W + 20 * (1 + e ^ 2) + A * (7 + 2 * e + 4 * u)) * W
    change E ≤ m + 20 * (1 + e ^ 2) + A * W * (7 + 2 * e + 4 * u) at h
    linarith only [h, h', hm]
  have he : 2 * e ≤ 1 + e ^ 2 := by nlinarith only [sq_nonneg (e - 1)]
  have hquad : 4 * A * u ≤ q / 2 + 8 * A ^ 2 := by nlinarith only [sq_nonneg (u - 4 * A), hu]
  have ha := mul_le_mul_of_nonneg_left he hA
  have hb : 0 ≤ (7 * A + 8 * A ^ 2) * e ^ 2 := by positivity
  have hq : q ≤ 2 * (m / W) + excessConstant D * (1 + e ^ 2) := by
    change q ≤ 2 * (m / W) + 2 * (20 + 8 * A + 8 * A ^ 2) * (1 + e ^ 2)
    nlinarith only [hscaled, hquad, ha, hb]
  have h' := (div_le_iff₀ hw₀).mp hq
  have hm : m / W * W = m := div_mul_cancel₀ _ hw₀.ne'
  linarith only [h', hm]

end

end KPZ.MeetingPartition
