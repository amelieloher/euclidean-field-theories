module

public import SigmaModel.Proofs.Moves.ObservationSelectors.SpinParameters
public import SigmaModel.Proofs.Moves.ObservationSelectors.PowerStability
public import SigmaModel.Proofs.Moves.ObservationSelectors.Certificates

/-!
# Strict and weak margins for the smoothed direction tests
P2:L1590–1598, L1618–1649, L1694–1706, L1736–1738.

The finite differences are compared at the original field. The buffered
short-chord test handles the perturbation of the computed increment.
-/

public section

open Set SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors.SpinParameters

noncomputable section

variable {R n : ℕ} [NeZero R]
variable {P : SpinParameters} {d : Tests} {U : Config (Site R R) n → ℝ}
variable {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
variable {b step : ℝ} {r Dsw : ℕ} {high : Bool} {y : Site R R} {hn : 3 ≤ n}

local notation "W" => P.weightData d b step r Dsw Δ high y
local notation "F" => fun v => P.scale high * spinEnergy d U v

/-- Bounds for a single perturbation of the read field. -/
structure Nearby (q v : Config (Site R R) n) (z : Sph n) (E : ℝ) : Prop where
  chord_le : ∀ e : Bond R, e.1 ∈ (W).readSet → e.tip ∈ (W).readSet →
    |chord v e - chord q e| ≤ d.τ / 128
  end_le : ∀ e : Incident (W).supportSites,
    |chord (fineFlow hn (W).cutoff z (W).time v) e.val -
      chord (fineFlow hn (W).cutoff z (W).time q) e.val| ≤ d.τ / 128
  power_le : ∀ s ≤ 4 * P.squareSide, |squarePower v y s - squarePower q y s| ≤ E
  switch_le : ∀ x, siteDist x y ≤ Dsw → |d.Ezero v x - d.Ezero q x| ≤ d.T / 10
  compare : q ∈ chart d.τ → (W).BufferGuard v →
    (∀ e : Incident (W).supportSites, chord q e.val ≤ d.τ / 8) →
    let j := differenceTests step ((W).energy hn v z)
    |j.1 - flowFirst (W).cutoff F q z| ≤ b ^ (-1 / 2 : ℝ) / 2 ∧
      |j.2 - flowSecond (W).cutoff F q z| ≤ P.slopeFloor / 12

/-- Smallness of the perturbation error in the square-power test. -/
structure PowerMargin (P : SpinParameters) (d : Tests) (E : ℝ) : Prop where
  mass_le : E ≤ P.minimumSquare / 4
  upper_le : E ≤ d.T
  ratio_le : (3 * P.squareRatio / 2 + 1) * E ≤ P.squareRatio * P.minimumSquare / 4
  curvature_le : P.squareCurvature * E ≤ P.slopeFloor / 12

variable {q v : Config (Site R R) n} {z : Sph n} {E : ℝ}

private theorem level_close (hP : P.Valid) (hM : PowerMargin P d E)
    (h : ∀ s ≤ 4 * P.squareSide, |squarePower v y s - squarePower q y s| ≤ E) :
    |P.level v high y - P.level q high y| ≤ P.slopeFloor / 12 := by
  cases high
  · change |P.ordinaryCurvature - P.ordinaryCurvature| ≤ _
    rw [sub_self, abs_zero]
    exact div_nonneg (P.slopeFloor_pos hP).le (by norm_num)
  · change |P.squareCurvature * squarePower v y P.squareSide -
        P.squareCurvature * squarePower q y P.squareSide| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hP.squareCurvature_pos]
    exact (mul_le_mul_of_nonneg_left (h _ (by omega)) hP.squareCurvature_pos.le).trans
      hM.curvature_le

private theorem square_margins (hP : P.Valid) (hM : PowerMargin P d E)
    (h : ∀ s ≤ 4 * P.squareSide, |squarePower v y s - squarePower q y s| ≤ E) :
    (P.StrictMass d q y → 3 * P.minimumSquare / 4 ≤ squarePower v y P.squareSide ∧
      squarePower v y P.squareSide ≤ 11 * d.T ∧
      squarePower v y (4 * P.squareSide) ≤ 3 * P.squareRatio / 2 * squarePower v y P.squareSide) ∧
    ((3 * P.minimumSquare / 4 ≤ squarePower v y P.squareSide ∧
      squarePower v y P.squareSide ≤ 11 * d.T ∧
      squarePower v y (4 * P.squareSide) ≤ 3 * P.squareRatio / 2 * squarePower v y P.squareSide) →
      P.WeakMass d q y) :=
  mass_thresholds hP.squareRatio_pos hP.minimumSquare_pos hM.mass_le hM.upper_le hM.ratio_le
    (h _ (by omega)) (h _ le_rfl)

/-- The endpoint guards transferred to the pole, without assuming it is in the chart. -/
theorem guards_of_accept (hτ : 0 < d.τ)
    (h : Nearby (P := P) (d := d) (U := U) (Δ := Δ) (b := b) (step := step)
      (r := r) (Dsw := Dsw) (high := high) (y := y) (hn := hn) q v z E)
    (hv : (W).Accept hn v z) :
    ∀ e : Incident (W).supportSites,
      chord q e.val ≤ d.τ / 16 ∧ chord (fineFlow hn (W).cutoff z (W).time q) e.val ≤ d.τ / 8 := by
  intro e
  have he := (W).ends_subset e.val e.2
  have ha : chord v e.val ≤ d.τ / 20 ∧
      chord (fineFlow hn (W).cutoff z (W).time v) e.val ≤ 5 * d.τ / 64 := hv.2.1 e
  have h₀ := (abs_le.mp (h.chord_le e.val he.1 he.2)).1
  have h₁ := (abs_le.mp (h.end_le e)).1
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- On a supported guard the true weak slope, curvature and power tests hold. -/
theorem weak_of_accept (hP : P.Valid) (hM : PowerMargin P d E)
    (hτ : 0 < d.τ) (hq : q ∈ chart d.τ)
    (h : Nearby (P := P) (d := d) (U := U) (Δ := Δ) (b := b) (step := step)
      (r := r) (Dsw := Dsw) (high := high) (y := y) (hn := hn) q v z E)
    (hv : (W).Accept hn v z) :
    (high = true → P.WeakMass d q y) ∧
    (high = false → ∀ x, siteDist x y ≤ Dsw → d.Ezero q x ≤ (3.8 : ℝ) * d.T) ∧
    flowFirst (W).cutoff F q z ≤ b ^ (-1 / 2 : ℝ) ∧
    flowSecond (W).cutoff F q z ≤ -2 * P.level q high y := by
  have hm : high = true → P.WeakMass d q y := by
    intro hh
    apply (square_margins hP hM h.power_le).2
    have hs := hv.2.2.1
    simpa only [SpinParameters.weightData, hh, ite_true] using hs
  have hsw : high = false → ∀ x, siteDist x y ≤ Dsw →
      d.Ezero q x ≤ (3.8 : ℝ) * d.T := by
    intro hh x hx
    have hs := hv.2.2.1
    have hs' : ∀ x, siteDist x y ≤ Dsw → d.Ezero v x ≤ 37 * d.T / 10 := by
      simpa only [SpinParameters.weightData, hh, Bool.false_eq_true, ite_false] using hs
    linarith [hs' x hx, (abs_le.mp (h.switch_le x hx)).1]
  have hs e := ((guards_of_accept hτ h hv e).1).trans (show d.τ / 16 ≤ d.τ / 8 by linarith)
  obtain ⟨h₁, h₂⟩ := h.compare hq hv.1 hs
  refine ⟨hm, hsw, ?_, ?_⟩
  · have hd := (abs_le.mp h₁).1
    have hz := hv.2.2.2.1
    change (differenceTests step ((W).energy hn v z)).1 ≤ 1 / 2 * b ^ (-1 / 2 : ℝ) at hz
    linarith
  · exact (curvature_thresholds (P.slopeFloor_pos hP) (P.slopeFloor_le hP d q high y hm)
      h₂ (level_close hP hM h.power_le)).2 hv.2.2.2.2

/-- All fields in the cap satisfy the computed tests in a strict direction. -/
theorem accept_of_strict (hP : P.Valid) (hM : PowerMargin P d E)
    (hτ : 0 < d.τ) (hT : 0 < d.T) (hb : 0 < b) (htests : P.TestsOn d U b)
    (hq : ∀ e : Bond R, chord q e ≤ d.τ / 32)
    (hm : high = true → P.StrictMass d q y)
    (hsw : high = false → ∀ x, siteDist x y ≤ Dsw → d.Ezero q x ≤ 16 / 5 * d.T)
    (hz : z ∈ P.strictDirections d U q high y)
    (h : Nearby (P := P) (d := d) (U := U) (Δ := Δ) (b := b) (step := step)
      (r := r) (Dsw := Dsw) (high := high) (y := y) (hn := hn) q v z E) :
    (W).Accept hn v z := by
  have hqc : q ∈ chart d.τ := fun e => (hq e).trans_lt (by linarith)
  have hm' : high = true → P.WeakMass d q y := by
    intro hh
    obtain ⟨h₁, h₂, h₃⟩ := hm hh
    refine ⟨by linarith [hP.minimumSquare_pos], by linarith, h₃.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith [hP.squareRatio_pos])
      (hP.minimumSquare_pos.le.trans h₁)
  have hH := P.slopeFloor_le hP d q high y hm'
  have hHs := P.slopeFloor_pos hP
  have hstart e (h₁ : e.1 ∈ (W).readSet) (h₂ : e.tip ∈ (W).readSet) :
      chord v e ≤ d.τ / 20 := by
    linarith [hq e, (abs_le.mp (h.chord_le e h₁ h₂)).2]
  have hg : (W).BufferGuard v :=
    fun e h₁ h₂ => hstart e ((W).buffer_subset h₁) ((W).buffer_subset h₂)
  have hstart' (e : Incident (W).supportSites) : chord q e.val ≤ d.τ / 8 :=
    (hq e.val).trans (by linarith)
  obtain ⟨a₁, a₂⟩ := h.compare hqc hg hstart'
  have hz' : flowFirst (W).cutoff F q z ≤ 0 ∧
      flowSecond (W).cutoff F q z ≤ -4 * P.level q high y := hz
  have hweak := htests.weak q hqc y high (fun e he => hstart' ⟨e, he⟩) hm' z
    (hz'.1.trans (Real.rpow_nonneg hb.le _)) (hz'.2.trans (by linarith))
    (fun t => fineFlow hn (W).cutoff z t q) (fineFlow_isProjected hn (W).cutoff z q)
  have he (e : Incident (W).supportSites) :
      chord (fineFlow hn (W).cutoff z (W).time q) e.val ≤ d.τ / 16 := by
    have hd := (hweak.1 1 zero_le_one le_rfl).2
    rw [mul_one] at hd
    change (∀ x, ‖(fineFlow hn (W).cutoff z (W).time q x : Amb n) - q x‖ ≤ d.τ / 64) at hd
    have hb := abs_chord_sub_le (fineFlow hn (W).cutoff z (W).time q) q e.val
    linarith [hq e.val, hd e.val.1, hd e.val.tip, (abs_le.mp hb).2]
  refine ⟨hg, fun e => ⟨hstart e.val ((W).ends_subset e.val e.2).1 ((W).ends_subset e.val e.2).2,
    by
      change chord (fineFlow hn (W).cutoff z (W).time v) e.val ≤ 5 * d.τ / 64
      linarith [he e, (abs_le.mp (h.end_le e)).2]⟩, ?_, ?_, ?_⟩
  · split_ifs with hh
    · exact (square_margins hP hM h.power_le).1 (hm hh)
    · intro x hx
      have hf : high = false := Bool.eq_false_of_not_eq_true hh
      change d.Ezero v x ≤ 37 * d.T / 10
      linarith [hsw hf x hx, (abs_le.mp (h.switch_le x hx)).2]
  · change (differenceTests step ((W).energy hn v z)).1 ≤ 1 / 2 * b ^ (-1 / 2 : ℝ)
    linarith [hz'.1, (abs_le.mp a₁).2]
  · exact (curvature_thresholds hHs hH a₂ (level_close hP hM h.power_le)).1 hz'.2

end
end SigmaModel.CompactObservationSelectors.SpinParameters
