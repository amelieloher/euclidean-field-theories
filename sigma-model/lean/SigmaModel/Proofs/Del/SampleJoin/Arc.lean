module

public import SigmaModel.Defs.Del.Path
public import SigmaModel.Proofs.Join.StepTaylor.Angle

/-!
# Sampled arcs for DelSampleJoin

Convert a chord-speed estimate to the arc parameter required by BallPath,
P2:L3912 and P2:L4511–4517.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del

variable {R : ℕ} [NeZero R]

/-- A pointwise chord-speed bound can be converted to the maximum angular speed. -/
theorem compactArc_of_chordSpeed {t : Tests} {P : Finset (Site R R)} {E : Spins R 3 → ℝ}
    {height δ speed : ℝ} {v : ℝ → Spins R 3} (hspeed : 0 < speed)
    (hv : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      agreesOff P (v 0) (v a) ∧ marginAt t P δ (v a) ∧ E (v a) ≤ height)
    (hlip : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖(v a x : Amb 3) - v b x‖ ≤ speed * |a - b|) :
    compactArc t P E height δ (Real.pi / 2 * speed) (v 0) (v 1) := by
  let len := Real.pi / 2 * speed
  have hlen : 0 < len := by dsimp [len]; positivity
  have hparam (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) len) :
      a / len ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha.1 hlen.le, (div_le_iff₀ hlen).mpr (by simpa using ha.2)⟩
  refine ⟨hlen.le, fun a => v (a / len), by simp, ?_,
    fun a ha => hv _ (hparam a ha), fun a ha b hb x => ?_⟩
  · change v (len / len) = v 1
    rw [div_self hlen.ne']
  · calc
      _ ≤ Real.pi / 2 * ‖(v (a / len) x : Amb 3) - v (b / len) x‖ :=
        Tools.unit_angle_le_mul_norm_sub
          (norm_eq_of_mem_sphere (v (a / len) x)) (norm_eq_of_mem_sphere (v (b / len) x))
      _ ≤ Real.pi / 2 * (speed * |a / len - b / len|) :=
        mul_le_mul_of_nonneg_left (hlip _ (hparam a ha) _ (hparam b hb) x) (by positivity)
      _ = |a - b| := by
        rw [div_sub_div_same, abs_div, abs_of_pos hlen, ← mul_assoc]
        change len * (|a - b| / len) = _
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hlen.ne']

theorem compactArc_reverse {t : Tests} {P : Finset (Site R R)} {E : Spins R 3 → ℝ}
    {height δ len : ℝ} {q q' : Spins R 3} (h : compactArc t P E height δ len q q') :
    compactArc t P E height δ len q' q := by
  obtain ⟨hlen, v, h0, h1, hproperty, hangle⟩ := h
  have hparam (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) len) :
      len - a ∈ Set.Icc (0 : ℝ) len := ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩
  refine ⟨hlen, fun a => v (len - a), by simpa, by simpa, fun a ha => ?_, fun a ha b hb x => ?_⟩
  · have hstart := (hproperty len ⟨hlen, le_rfl⟩).1
    rw [h1] at hstart
    obtain ⟨hoff, hmargin, henergy⟩ := hproperty _ (hparam a ha)
    exact ⟨fun x hx => (hstart x hx).symm.trans (hoff x hx), hmargin, henergy⟩
  · have hab := hangle _ (hparam a ha) _ (hparam b hb) x
    rwa [show len - a - (len - b) = -(a - b) by ring, abs_neg] at hab

theorem compactArc_mono_energy {t : Tests} {P : Finset (Site R R)} {E : Spins R 3 → ℝ}
    {height height' δ len : ℝ} {q q' : Spins R 3} (hh : height ≤ height')
    (h : compactArc t P E height δ len q q') : compactArc t P E height' δ len q q' := by
  obtain ⟨hlen, v, h0, h1, hp, hl⟩ := h
  exact ⟨hlen, v, h0, h1, fun a ha => ⟨(hp a ha).1, (hp a ha).2.1,
    (hp a ha).2.2.trans hh⟩, hl⟩

theorem compactArc_endpoints {t : Tests} {P : Finset (Site R R)} {E : Spins R 3 → ℝ}
    {height δ len : ℝ} {q q' : Spins R 3} (h : compactArc t P E height δ len q q') :
    (marginAt t P δ q ∧ E q ≤ height) ∧
      agreesOff P q q' ∧ marginAt t P δ q' ∧ E q' ≤ height := by
  obtain ⟨hl, v, h0, h1, hp, _⟩ := h
  exact ⟨h0 ▸ (hp 0 ⟨le_rfl, hl⟩).2, h1 ▸ hp len ⟨hl, le_rfl⟩⟩

end SigmaModel.DelSampleJoin
