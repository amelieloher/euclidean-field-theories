module

public import SigmaModel.Proofs.Cost.AngleChord.Scales

/-! Uniform deterministic weights for the degree-one telescope, L5007 and L5018. -/

public section

namespace SigmaModel.CostAngleChord

open Real

/-- Bounds following from the prediction's relative amplitude error and grid spacing. -/
theorem amplitude_path {n L l h : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (β : ℝ) (B : ℕ → ℝ) (Z : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hB : ∀ i ≤ l + h, IsRemaining n β ((L : ℝ) ^ i) (B i))
    (hB₀ : 1 ≤ B (l + h))
    (hZ : ∀ m ≤ h, |Z m / spinAmplitude n 1 (B l) (B (l + m)) - 1| ≤
      A / B (l + m)) :
    (∀ m ≤ h, |Z m| ≤ 1 + A) ∧
    (∀ m < h, |Z m - Z (m + 1)| ≤ (2 * A + 2 * stiffGamma n L) / B (l + h)) ∧
    |Z h - 1| ≤ (A + 2 * stiffGamma n L * h) / B (l + h) := by
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ l + h) : B j ≤ B i :=
    SpinPredictionBounds.remaining_anti hn hL (hB i (hij.trans hj)) (hB j hj) hij
  have hpos (i : ℕ) (hi : i ≤ l + h) : 0 < B i :=
    zero_lt_one.trans_le (hB₀.trans (hmono i (l + h) hi le_rfl))
  let S := fun m => spinAmplitude n 1 (B l) (B (l + m))
  have hS (m : ℕ) (hm : m ≤ h) : 0 < S m ∧ S m ≤ 1 := by
    have hb := hpos (l + m) (by omega)
    have hu := hpos l (by omega)
    exact ⟨(amplitude_bounds hn hb (hmono l (l + m) (by omega) (by omega))).1.trans_lt'
      (div_pos hb hu), (amplitude_bounds hn hb (hmono l (l + m) (by omega) (by omega))).2⟩
  have hclose (m : ℕ) (hm : m ≤ h) : |Z m - S m| ≤ A / B (l + h) := by
    have hp := (hS m hm).1
    have he := hZ m hm
    change |Z m / S m - 1| ≤ _ at he
    rw [← div_self hp.ne', ← sub_div, abs_div, abs_of_pos hp] at he
    have he' := (div_le_iff₀ hp).mp he
    calc
      _ ≤ A / B (l + m) * S m := he'
      _ ≤ A / B (l + m) := mul_le_of_le_one_right (div_nonneg hA (hpos _ (by omega)).le) (hS m hm).2
      _ ≤ _ := div_le_div_of_nonneg_left hA (by linarith) (hmono _ _ (by omega) le_rfl)
  have hZbound (m : ℕ) (hm : m ≤ h) : |Z m| ≤ 1 + A := by
    calc
      _ = |Z m - S m + S m| := by ring_nf
      _ ≤ |Z m - S m| + |S m| := abs_add_le ..
      _ ≤ A + 1 := add_le_add ((hclose m hm).trans (div_le_self hA hB₀))
        (by rw [abs_of_pos (hS m hm).1]; exact (hS m hm).2)
      _ = _ := add_comm ..
  have hspacing (i j : ℕ) (hij : i ≤ j) (hj : j ≤ l + h) :
      B i - B j ≤ 2 * stiffGamma n L * (j - i : ℕ) :=
    (SpinPredictionBounds.remaining_spacing hn hL (hB i (hij.trans hj))
      (hB j hj) hij (hB₀.trans (hmono j (l + h) hj le_rfl))).2
  refine ⟨hZbound, ?_, ?_⟩
  · intro m hm
    have hdiff : |S m - S (m + 1)| ≤ 2 * stiffGamma n L / B (l + h) := by
      calc
        _ ≤ (B (l + m) - B (l + (m + 1))) / B (l + m) :=
          amplitude_sub_le hn (hpos _ (by omega)) (hmono _ _ (by omega) (by omega))
            (hmono _ _ (by omega) (by omega))
        _ ≤ (2 * stiffGamma n L) / B (l + m) := by
          apply div_le_div_of_nonneg_right _ (hpos _ (by omega)).le
          simpa only [show l + (m + 1) - (l + m) = 1 by omega, Nat.cast_one, mul_one]
            using hspacing (l + m) (l + (m + 1)) (by omega) (by omega)
        _ ≤ _ := div_le_div_of_nonneg_left
          (by linarith [SpinPredictionBounds.gamma_pos hn hL]) (by linarith)
          (hmono _ _ (by omega) le_rfl)
    calc
      _ = |(Z m - S m) + (S m - S (m + 1)) - (Z (m + 1) - S (m + 1))| := by
        congr 1
        ring
      _ ≤ |Z m - S m| + |S m - S (m + 1)| + |Z (m + 1) - S (m + 1)| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le ..) _)
      _ ≤ _ := by
        have := add_le_add (add_le_add (hclose m hm.le) hdiff) (hclose (m + 1) hm)
        refine this.trans_eq ?_
        ring
  · have hlast : |S h - 1| ≤ 2 * stiffGamma n L * h / B (l + h) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hS h le_rfl).2), neg_sub]
      have hratio := (amplitude_bounds hn (hpos _ le_rfl)
        (hmono l (l + h) (by omega) le_rfl)).1
      have hdiff := hspacing l (l + h) (by omega) le_rfl
      rw [Nat.add_sub_cancel_left] at hdiff
      calc
        _ ≤ 1 - B (l + h) / B l := by linarith
        _ = (B l - B (l + h)) / B l := by rw [sub_div, div_self (hpos l (by omega)).ne']
        _ ≤ (2 * stiffGamma n L * h) / B l :=
          div_le_div_of_nonneg_right hdiff (hpos l (by omega)).le
        _ ≤ _ := div_le_div_of_nonneg_left
          (by have := SpinPredictionBounds.gamma_pos hn hL; positivity)
          (by linarith) (hmono _ _ (by omega) le_rfl)
    calc
      _ = |Z h - S h + (S h - 1)| := by congr 1; ring
      _ ≤ |Z h - S h| + |S h - 1| := abs_add_le ..
      _ ≤ _ := by
        have := add_le_add (hclose h le_rfl) hlast
        rw [add_div]
        exact this

end SigmaModel.CostAngleChord
