module

public import SigmaModel.Proofs.Spin.Prediction.Scales

/-!
# Uniform thresholds for the moment estimates
L3535–L3548. The earlier levels inherit the terminal margin and the
required lower bounds on their strengths.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open scoped NNReal ENNReal

theorem period_scales {n L N j : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β M₀ Pper : ℝ} (hM₀ : 0 ≤ M₀) (hPper : 0 ≤ Pper) (b B : ℕ → ℝ)
    (hsc : ∀ i ≤ N, IsRemaining n β ((L : ℝ)^i) (B i) ∧ |b i-B i| ≤ M₀)
    (hj : j ≤ N) (hBj : 2*M₀+4 ≤ B j)
    (hgap : 2*stiffGamma n L*Pper ≤ B j*Real.log L) :
    (∀ i ≤ j, B j + stiffGamma n L*(j-i : ℕ) ≤ B i ∧
      1 < b i ∧ 1 < B i ∧ B i/2 ≤ b i ∧ b i/2 ≤ B i) ∧
    (∀ i < j, |b (i+1)-b i| ≤ 2*stiffGamma n L+2*M₀) ∧
    ∀ t w : ℕ, LocMargin L N j t w (B j) Pper →
      ∀ i ≤ j, LocMargin L N i t w (B i) Pper := by
  have hBj₁ : 1 ≤ B j := by linarith
  have hanti (i : ℕ) (hi : i ≤ j) : B j ≤ B i :=
    remaining_anti hn hL (hsc i (hi.trans hj)).1 (hsc j hj).1 hi
  have hlog (i : ℕ) (hi : i ≤ j) :=
    log_comparison hM₀ (hBj.trans (hanti i hi)) (hsc i (hi.trans hj)).2
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun t w hm i hi => ?_⟩
  · have hs := remaining_spacing hn hL (hsc i (hi.trans hj)).1 (hsc j hj).1 hi hBj₁
    exact ⟨by linarith [hs.1],(hlog i hi).1,(hlog i hi).2.1,
      (hlog i hi).2.2.2.1,(hlog i hi).2.2.1⟩
  · have h := remaining_spacing hn hL (hsc i (by omega)).1 (hsc (i+1) (by omega)).1
      (Nat.le_succ _) (hBj₁.trans (hanti (i+1) (by omega)))
    simp only [Nat.add_sub_cancel_left,Nat.cast_one,mul_one] at h
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hsc i (by omega)).2
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hsc (i+1) (by omega)).2
    exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1,gamma_pos hn hL]⟩
  · exact margin_down hn hL (hsc i (hi.trans hj)).1 (hsc j hj).1 hi hBj₁ hPper hgap hm

theorem score_absorb {b M C : ℝ} (hb : 0 < b) (hC : C ≤ b) :
    C*b^(-M-5) ≤ b^(-M-4) := by
  calc
    _ ≤ b*b^(-M-5) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hb.le _)
    _ = b^(1:ℝ)*b^(-M-5) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hb]; congr 1; ring

theorem tail_power {b M p : ℝ} (hb : 0 < b) (hp : 0 < p) {z : ℝ≥0∞}
    (h : z ≤ ENNReal.ofReal (b^(-M*p))) :
    z^p⁻¹ ≤ ENNReal.ofReal (b^(-M)) := by
  calc
    _ ≤ (ENNReal.ofReal (b^(-M*p)))^p⁻¹ :=
      ENNReal.rpow_le_rpow h (inv_nonneg.mpr hp.le)
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hb.le _) (inv_nonneg.mpr hp.le),
        ← Real.rpow_mul hb.le]
      congr 1
      field_simp

end SigmaModel.SpinPredictionBounds
