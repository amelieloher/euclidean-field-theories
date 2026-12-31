module

public import KPZ.Proofs.Sec11.Optimal.MeetingPartition
import Mathlib.Tactic.Linarith

/-! # The chord and the comparison through the origin at the meeting times -/

namespace KPZ.MeetingPartition

public noncomputable section

@[expose] def backSlope (X : ℝ → Plane) (S t : ℝ) : Plane :=
  (S + t)⁻¹ • (X (-S) - X t)

@[expose] def meetingChord (X : ℝ → Plane) (S t u : ℝ) : Plane :=
  X t + (t - u) • backSlope X S t

@[expose] def meetingTrial (X : ℝ → Plane) (S t u : ℝ) : Plane :=
  if u ≤ -2 then ((-2 - u) / (S - 2)) • X (-S) else ((u + 1) / (t + 1)) • X t

@[expose] def middlePartition : MeetingPartition (-2) (-1) :=
  .edge (by norm_num) 0 le_rfl

@[expose] def aroundMeeting {S t : ℝ} (P : MeetingPartition (-S) (-2))
    (Q : MeetingPartition (-1) t) : MeetingPartition (-S) t := P.join (middlePartition.join Q)

theorem chord_inc (X : ℝ → Plane) (S t u v : ℝ) :
    meetingChord X S t v - meetingChord X S t u = (v - u) • (-backSlope X S t) := by
  unfold meetingChord
  rw [add_sub_add_left_eq_sub, ← sub_smul, smul_neg, ← neg_smul]
  congr 1
  ring

theorem chord_start (X : ℝ → Plane) {S t : ℝ} (h : 0 < S + t) :
    meetingChord X S t (-S) = X (-S) := by
  unfold meetingChord backSlope
  rw [show t - -S = S + t by ring, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  abel

theorem chord_end (X : ℝ → Plane) (S t : ℝ) : meetingChord X S t t = X t := by
  simp only [meetingChord, sub_self, zero_smul, add_zero]

theorem chord_norm (X : ℝ → Plane) {S t u : ℝ}
    (ht : t ≤ 0) (hu : -S ≤ u) (hut : u ≤ t) (hx : ‖X t‖ ≤ 1) :
    ‖meetingChord X S t u‖ ≤ 1 + S * ‖backSlope X S t‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hut)]
  exact add_le_add hx (mul_le_mul_of_nonneg_right (by linarith only [ht, hu]) (norm_nonneg _))

theorem trial_start (X : ℝ → Plane) {S t : ℝ} (hS : 8 ≤ S) :
    meetingTrial X S t (-S) = X (-S) := by
  have hp : S - 2 ≠ 0 := by linarith only [hS]
  rw [meetingTrial, ite_eq_left (show -S ≤ -2 by linarith only [hS]),
    show -2 - -S = S - 2 by ring, div_self hp, one_smul]

theorem trial_end (X : ℝ → Plane) {S t : ℝ} (ht : -(1 / 4) ≤ t) :
    meetingTrial X S t t = X t := by
  have hp : t + 1 ≠ 0 := by linarith only [ht]
  rw [meetingTrial, ite_eq_right (show ¬ t ≤ -2 by linarith only [ht]), div_self hp, one_smul]

theorem trial_left_zero (X : ℝ → Plane) (S t : ℝ) : meetingTrial X S t (-2) = 0 := by
  simp only [meetingTrial, le_refl, ite_true, sub_self, zero_div, zero_smul]

theorem trial_right_zero (X : ℝ → Plane) (S t : ℝ) : meetingTrial X S t (-1) = 0 := by
  norm_num [meetingTrial]

theorem trial_norm_left (X : ℝ → Plane) {S t u : ℝ} (hS : 8 ≤ S) (hu : -S ≤ u) (hu' : u ≤ -2) :
    ‖meetingTrial X S t u‖ ≤ ‖X (-S)‖ := by
  have hD : 0 < S - 2 := by linarith only [hS]
  rw [meetingTrial, ite_eq_left hu', norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu') hD.le)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hD).mpr (by linarith only [hu]))

theorem trial_norm_right (X : ℝ → Plane) {S t u : ℝ} (ht : -(1 / 4) ≤ t) (hu : -1 ≤ u)
    (hu' : u ≤ t) : ‖meetingTrial X S t u‖ ≤ ‖X t‖ := by
  have hD : 0 < t + 1 := by linarith only [ht]
  rw [meetingTrial, ite_eq_right (show ¬ u ≤ -2 by linarith only [hu]), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by linarith only [hu]) hD.le)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hD).mpr (by linarith only [hu']))

private theorem trial_inc_left (X : ℝ → Plane) (S t u v : ℝ) (hu : u ≤ -2) (hv : v ≤ -2) :
    meetingTrial X S t v - meetingTrial X S t u = (v - u) • (-(S - 2)⁻¹ • X (-S)) := by
  rw [meetingTrial, meetingTrial, ite_eq_left hu, ite_eq_left hv, ← sub_smul, smul_smul]
  congr 1
  simp only [div_eq_mul_inv]
  ring

private theorem trial_inc_right (X : ℝ → Plane) (S t u v : ℝ) (hu : -1 ≤ u) (hv : -1 ≤ v) :
    meetingTrial X S t v - meetingTrial X S t u = (v - u) • ((t + 1)⁻¹ • X t) := by
  rw [meetingTrial, meetingTrial, ite_eq_right (show ¬ u ≤ -2 by linarith only [hu]),
    ite_eq_right (show ¬ v ≤ -2 by linarith only [hv]), ← sub_smul, smul_smul]
  congr 1
  simp only [div_eq_mul_inv]
  ring

private theorem linear_energy_endpoints {a b : ℝ} (P : MeetingPartition a b) (e : Plane)
    (X : ℝ → Plane) (hX : ∀ u v, a ≤ u → u < v → v ≤ b → X v - X u = (v - u) • e) :
    P.energy X = ‖X b - X a‖ ^ 2 / (2 * (b - a)) := by
  have hall (P' : MeetingPartition a b) : P'.AllEdges (fun _ _ _ _ => True) := by
    clear P hX
    induction P' with
    | edge => trivial
    | join _ _ hl hr => exact ⟨hl, hr⟩
  calc
    P.energy X = P.sum (fun u v _ _ => (v - u) * (‖e‖ ^ 2 / 2)) := by
      apply P.sum_eq
      apply P.all_mono (hall P)
      intro u v huv _ hu hv _ _
      rw [hX u v (P.node_mem hu).1 huv (P.node_mem hv).2, norm_smul, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr huv)]
      field_simp [sub_ne_zero.mpr huv.ne']
    _ = (b - a) * (‖e‖ ^ 2 / 2) := by
      rw [P.sum_mul, P.sum_eq_sub (fun u => u)]
    _ = _ := by
      rw [hX a b le_rfl P.lt le_rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr P.lt)]
      field_simp [sub_ne_zero.mpr P.lt.ne']

theorem trial_residual_energy {S t : ℝ} (P : MeetingPartition (-S) (-2))
    (Q : MeetingPartition (-1) t) (X : ℝ → Plane) (hS : 8 ≤ S)
    (ht : -(1 / 4) ≤ t) (ht₀ : t ≤ 0) (hx : ‖X t‖ ≤ 1) :
    (aroundMeeting P Q).energy (fun u => meetingTrial X S t u - meetingChord X S t u) ≤
      20 * (1 + ‖backSlope X S t‖ ^ 2) := by
  let Z := fun u => meetingTrial X S t u - meetingChord X S t u
  let e := backSlope X S t
  have hstart : Z (-S) = 0 := by
    dsimp [Z]
    rw [trial_start X hS, chord_start X (by linarith only [hS, ht]), sub_self]
  have hend : Z t = 0 := by dsimp [Z]; rw [trial_end X ht, chord_end, sub_self]
  have hl : P.energy Z = ‖Z (-2) - Z (-S)‖ ^ 2 / (2 * (-2 - -S)) := by
    apply linear_energy_endpoints P (-(S - 2)⁻¹ • X (-S) + e)
    intro u v hu huv hv
    have hu' := huv.le.trans hv
    dsimp [Z, e]
    rw [sub_sub_sub_comm, trial_inc_left X S t u v hu' hv, chord_inc, ← smul_sub, sub_neg_eq_add]
  have hr : Q.energy Z = ‖Z t - Z (-1)‖ ^ 2 / (2 * (t - -1)) := by
    apply linear_energy_endpoints Q ((t + 1)⁻¹ • X t + e)
    intro u v hu huv hv
    have hv' := hu.trans huv.le
    dsimp [Z, e]
    rw [sub_sub_sub_comm, trial_inc_right X S t u v hu hv', chord_inc, ← smul_sub, sub_neg_eq_add]
  have hch (u : ℝ) (hu : -2 ≤ u) (hu' : u ≤ -1) : ‖meetingChord X S t u‖ ≤ 1 + 2 * ‖e‖ := by
    unfold meetingChord
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith only [ht, hu'] : 0 ≤ t - u)]
    exact add_le_add hx (mul_le_mul_of_nonneg_right (by linarith only [ht₀, hu]) (norm_nonneg e))
  have hZ₂ : ‖Z (-2)‖ ≤ 1 + 2 * ‖e‖ := by
    dsimp [Z]
    rw [trial_left_zero, zero_sub, norm_neg]
    exact hch _ le_rfl (by norm_num)
  have hZ₁ : ‖Z (-1)‖ ≤ 1 + 2 * ‖e‖ := by
    dsimp [Z]
    rw [trial_right_zero, zero_sub, norm_neg]
    exact hch _ (by norm_num) le_rfl
  have hmid : ‖Z (-1) - Z (-2)‖ = ‖e‖ := by
    dsimp [Z, e]
    rw [trial_right_zero, trial_left_zero, sub_sub_sub_comm, sub_self, chord_inc, zero_sub]
    norm_num
  change P.energy Z + (‖Z (-1) - Z (-2)‖ ^ 2 / (2 * (-1 - -2)) + Q.energy Z) ≤ _
  rw [hl, hr, hstart, hend, hmid, sub_zero, zero_sub, norm_neg]
  have hleft : ‖Z (-2)‖ ^ 2 / (2 * (-2 - -S)) ≤ (1 + 2 * ‖e‖) ^ 2 := by
    apply (div_le_iff₀ (by linarith only [hS] : 0 < 2 * (-2 - -S))).mpr
    have hsq : ‖Z (-2)‖ ^ 2 ≤ (1 + 2 * ‖e‖) ^ 2 := by gcongr
    exact hsq.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hS]))
  have hright : ‖Z (-1)‖ ^ 2 / (2 * (t - -1)) ≤ (1 + 2 * ‖e‖) ^ 2 := by
    apply (div_le_iff₀ (by linarith only [ht] : 0 < 2 * (t - -1))).mpr
    have hsq : ‖Z (-1)‖ ^ 2 ≤ (1 + 2 * ‖e‖) ^ 2 := by gcongr
    exact hsq.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith only [ht]))
  have h20 : 2 * (1 + 2 * ‖e‖) ^ 2 + ‖e‖ ^ 2 / 2 ≤ 20 * (1 + ‖e‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖e‖ - 1), sq_nonneg ‖e‖]
  linarith only [hleft, hright, h20]

end

end KPZ.MeetingPartition
