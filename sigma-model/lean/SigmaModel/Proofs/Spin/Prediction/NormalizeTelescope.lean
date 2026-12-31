module

public import SigmaModel.Proofs.Spin.Prediction.Telescope
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-!
# Normalizing the telescope
L3544–L3548. Relative amplitude estimates and SpinErrorSum control the
conditional error uniformly in the starting and terminal levels.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory
open scoped ENNReal NNReal

theorem spinNu_nonneg {n l : ℕ} (hn : 3 ≤ n) : 0 ≤ spinNu n l := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold spinNu harmonicExponent
  refine div_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
    (by norm_num)

theorem amplitude_ratio_bound {n l : ℕ} {β B C z w A : ℝ}
    (hβ : 0 < β) (hB : 0 < B) (hC : 0 < C) (_hA : 0 ≤ A)
    (hAB : 2*A ≤ B) (hAC : 2*A ≤ C)
    (hz : |z / spinAmplitude n l β B - 1| ≤ A/B)
    (hw : |w / spinAmplitude n l β C - 1| ≤ A/C) :
    0 < z ∧ 0 < w ∧ z/w ≤ 3*(B/C)^spinNu n l := by
  have hSB : 0 < spinAmplitude n l β B := Real.rpow_pos_of_pos (div_pos hB hβ) _
  have hSC : 0 < spinAmplitude n l β C := Real.rpow_pos_of_pos (div_pos hC hβ) _
  have hb : A/B ≤ 1/2 := (div_le_iff₀ hB).2 (by linarith)
  have hc : A/C ≤ 1/2 := (div_le_iff₀ hC).2 (by linarith)
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp (hz.trans hb)
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp (hw.trans hc)
  have hzlow : spinAmplitude n l β B / 2 ≤ z := by
    have h : 1/2 ≤ z/spinAmplitude n l β B := by linarith
    linarith [(le_div_iff₀ hSB).1 h]
  have hwlow : spinAmplitude n l β C / 2 ≤ w := by
    have h : 1/2 ≤ w/spinAmplitude n l β C := by linarith
    linarith [(le_div_iff₀ hSC).1 h]
  have hzhigh : z ≤ 3/2 * spinAmplitude n l β B :=
    (div_le_iff₀ hSB).1 (by linarith)
  have hzpos : 0 < z := (half_pos hSB).trans_le hzlow
  have hwpos : 0 < w := (half_pos hSC).trans_le hwlow
  refine ⟨hzpos, hwpos, ?_⟩
  have he : spinAmplitude n l β B / spinAmplitude n l β C = (B/C)^spinNu n l := by
    rw [spinAmplitude,spinAmplitude, ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  calc
    _ ≤ (3/2 * spinAmplitude n l β B) / (spinAmplitude n l β C / 2) :=
      div_le_div₀ (by positivity) hzhigh (half_pos hSC) hwlow
    _ = _ := by rw [← he]; ring

theorem normalized_sum (hSum : SpinErrorSum.Stmt) {n l : ℕ} (hn : 3 ≤ n)
    (c d M : ℝ) (hc : 0 < c) (hd : 0 < d) (hM : 1+spinNu n l < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B b : ℕ → ℝ) (k m : ℕ) (Z : ℕ → ℝ) (A D : ℝ),
      0 ≤ A → 0 ≤ D → 1 ≤ B (k+m) → 2*A ≤ B (k+m) →
      (∀ i ≤ k+m, B (k+m) + c * (k+m-i : ℕ) ≤ B i ∧ d * B i ≤ b i) →
      (∀ t ≤ m, |Z t / spinAmplitude n l (B k) (B (k+t)) - 1| ≤ A / B (k+t)) →
      0 < Z m ∧ (Z m)⁻¹ * (∑ i ∈ Finset.range m, Z i * (D * (b (k+i))^(-M))) ≤
        C * D * (B (k+m)) ^ (1-M) := by
  obtain ⟨C,hC,hSum⟩ := hSum c d (spinNu n l) M hc hd (spinNu_nonneg hn) (by linarith)
  refine ⟨3*C,by positivity,?_⟩
  intro B b k m Z A D hA hD hB hAB hs hZ
  have hpos (i : ℕ) (hi : i ≤ m) : 0 < B (k+i) := by
    have h := (hs (k+i) (by omega)).1
    have hnon : 0 ≤ c * (k+m-(k+i) : ℕ) := by positivity
    linarith
  have hlarge (i : ℕ) (hi : i ≤ m) : 2*A ≤ B (k+i) := by
    have h := (hs (k+i) (by omega)).1
    have hnon : 0 ≤ c * (k+m-(k+i) : ℕ) := by positivity
    linarith
  have hb₀ : 0 < B k := by simpa using hpos 0 (Nat.zero_le _)
  have hZm := (amplitude_ratio_bound hb₀ (hpos m le_rfl) (hpos m le_rfl)
    hA hAB hAB (hZ m le_rfl) (hZ m le_rfl)).1
  refine ⟨hZm,?_⟩
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range m, (3*D)*((B (k+i)/B (k+m))^spinNu n l*(b (k+i))^(-M)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := (Finset.mem_range.mp hi).le
      have hb : 0 < b (k+i) := (mul_pos hd (hpos i hi')).trans_le (hs (k+i) (by omega)).2
      have hr := (amplitude_ratio_bound hb₀ (hpos i hi') (hpos m le_rfl)
        hA (hlarge i hi') hAB (hZ i hi') (hZ m le_rfl)).2.2
      calc
        _ = (Z i/Z m)*(D*b (k+i)^(-M)) := by ring
        _ ≤ (3*(B (k+i)/B (k+m))^spinNu n l)*(D*b (k+i)^(-M)) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
        _ = _ := by ring
    _ = 3*D * ∑ i ∈ Finset.Ico k (k+m), (B i/B (k+m))^spinNu n l*(b i)^(-M) := by
      rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hSum B b k (k+m) (by omega) hB hs)
      (by positivity)).trans_eq (by ring)

end SigmaModel.SpinPredictionBounds
