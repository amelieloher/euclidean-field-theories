module

public import SigmaModel.Proofs.FieldLimit.Weights.Weights

/-! # FieldValueApprox, L7890–L7896 and L7942–L7946

The localized test has bounded variation and a uniform mass budget.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldValueProof

theorem localized_profile (ζ h : E2 → ℝ) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m : ℝ), 1 ≤ m → ∀ (f : E2 → ℝ),
      ContDiff ℝ 1 f → fieldJet 1 f < ⊤ →
      IsFieldBV (fieldLocalize ζ h m f) (2 * m) (D * (fieldJet 1 f).toReal) ∧
      (Function.support (fieldWeight m⁻¹ (fieldLocalize ζ h m f))).Finite ∧
      (∑' z, |fieldWeight m⁻¹ (fieldLocalize ζ h m f) z|) ≤ D * (fieldJet 1 f).toReal := by
  obtain ⟨C, hC, loc⟩ := FieldLocalization.proof ζ h hζ hh 1
  obtain ⟨W, hW, weights⟩ := FieldWeights.proof ζ h hζ hh
  let I : ℝ := ∫ x : E2, ((1 + ‖x‖) ^ 8)⁻¹
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  let D := 1 + C * I + W
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro m hm f hf hj
  let g := fieldLocalize ζ h m f
  obtain ⟨_, hi, hg, hsup, _, _, hjet, _⟩ := loc m hm f hf hj
  have hgj : fieldJet 1 g < ⊤ := hjet.trans_lt (ENNReal.mul_lt_top (by simp) hj)
  have hgj' : (fieldJet 1 g).toReal ≤ C * (fieldJet 1 f).toReal := by
    rw [← ENNReal.toReal_ofReal hC.le, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hj.ne) hjet
  have hv (x : E2) : (1 + ‖x‖) ^ 8 * ‖g x‖ ≤ (fieldJet 1 g).toReal := by
    simpa only [norm_iteratedFDeriv_zero] using fieldJet_pointwise (Nat.zero_le 1) hgj x
  have hd (x : E2) : (1 + ‖x‖) ^ 8 * ‖fderiv ℝ g x‖ ≤ (fieldJet 1 g).toReal := by
    simpa only [norm_iteratedFDeriv_one] using fieldJet_pointwise (le_refl 1) hgj x
  obtain ⟨hm2, _⟩ := fieldDecay_square_bound hg.continuous hv
  obtain ⟨hdi, hdi'⟩ := fieldDecay_integral_bound (hg.continuous_fderiv one_ne_zero) hd
  have hV : (∫ x, ‖fderiv ℝ g x‖) ≤ D * (fieldJet 1 f).toReal := by
    calc
      _ ≤ (fieldJet 1 g).toReal * I := hdi'
      _ ≤ C * (fieldJet 1 f).toReal * I := mul_le_mul_of_nonneg_right hgj' hI
      _ = C * I * (fieldJet 1 f).toReal := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) ENNReal.toReal_nonneg
  have hbound (x : E2) : |g x| ≤ (fieldJet 1 g).toReal := by
    rw [← Real.norm_eq_abs]
    have hw : 1 ≤ (1 + ‖x‖) ^ 8 := one_le_pow₀ (by linarith [norm_nonneg x])
    exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans (hv x)
  have hBV : IsFieldBV g (2 * m) (D * (fieldJet 1 f).toReal) := by
    refine ⟨hg.continuous.measurable, hi, hm2, by positivity, hsup, ⟨_, hbound⟩, ?_⟩
    intro u
    exact ((Bg.SmoothTranslationVariation.proof g hg).1 hdi u).trans
      (mul_le_mul_of_nonneg_right hV (norm_nonneg u))
  obtain ⟨hs, _, hb⟩ := weights m hm f hf hj
  refine ⟨hBV, hs, ?_⟩
  let w := fieldWeight m⁻¹ g
  have hnon (i : Fin 2) : 0 ≤
      (∑' z, |w z|) + m * Real.sqrt (∑' z, w z ^ 2) +
        m * (∑' z, |w (z + Bg.latticeStep i) - w z|) +
        m ^ 2 * Real.sqrt (∑' z, (w (z + Bg.latticeStep i) - w z) ^ 2) := by
    positivity
  have hsingle : (∑' z, |w z|) ≤
      (∑' z, |w z|) + m * Real.sqrt (∑' z, w z ^ 2) +
        m * (∑' z, |w (z + Bg.latticeStep (0 : Fin 2)) - w z|) +
        m ^ 2 * Real.sqrt (∑' z, (w (z + Bg.latticeStep (0 : Fin 2)) - w z) ^ 2) := by
    have hm0 : 0 ≤ m := by linarith
    have h1 : 0 ≤ m * Real.sqrt (∑' z, w z ^ 2) := by positivity
    have h2 : 0 ≤ m * (∑' z, |w (z + Bg.latticeStep (0 : Fin 2)) - w z|) := by positivity
    have h3 : 0 ≤ m ^ 2 * Real.sqrt
        (∑' z, (w (z + Bg.latticeStep (0 : Fin 2)) - w z) ^ 2) := by positivity
    linarith
  calc
    _ ≤ _ := hsingle.trans (Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_univ 0))
    _ ≤ W * (fieldJet 1 f).toReal := hb
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [mul_nonneg hC.le hI])
      ENNReal.toReal_nonneg

end SigmaModel.FieldValueProof
