module

public import SigmaModel.Proofs.Cost.AngleChord.Scales
public import SigmaModel.Statements.Mob.Radial

/-! L5188–L5191. The normalizations at the nearby reference and target levels. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

/-- Comparable remaining strengths give comparable positive degree-one amplitudes. -/
theorem reference_amplitude_ratio {n : ℕ} (hn : 3 ≤ n) {β b B : ℝ}
    (hβ : 0 < β) (hb : 0 < b) (hB : 0 < B) (hcomp : B ≤ 2*b) :
    0 < mobAmplitude n β B / mobAmplitude n β b ∧
      mobAmplitude n β B / mobAmplitude n β b ≤ 2 := by
  unfold mobAmplitude spinAmplitude
  rw [← Real.div_rpow (div_nonneg hB.le hβ.le) (div_nonneg hb.le hβ.le)]
  have he : B/β/(b/β) = B/b := by field_simp
  rw [he]
  have hν := CostAngleChord.degree_one_exponent hn
  refine ⟨Real.rpow_pos_of_pos (div_pos hB hb) _,?_⟩
  calc
    _ ≤ (2:ℝ)^spinNu n 1 := Real.rpow_le_rpow (div_nonneg hB.le hb.le)
      ((div_le_iff₀ hb).mpr hcomp) hν.1
    _ ≤ (2:ℝ)^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hν.2
    _ = _ := Real.rpow_one _

/-- The Lp reference error gains the inverse power from the reference depth. -/
theorem reference_depth_error {L : ℕ} (hL : 2 ≤ L) {b B M acc : ℝ}
    (hb : 1 ≤ b) (hB : b ≤ B) (hM : 0 ≤ M) (hacc : M ≤ acc)
    {k : ℕ} (hgap : b^M ≤ (L:ℝ)^k) :
    (Real.sqrt B)⁻¹/(L:ℝ)^k+B^(-acc) ≤ 2*b^(-M) := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hBpos : 0 < B := hbpos.trans_le hB
  have hroot : (Real.sqrt B)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hb.trans hB)
  have h₁ : (Real.sqrt B)⁻¹/(L:ℝ)^k ≤ b^(-M) := by
    calc
      _ ≤ 1/(L:ℝ)^k := div_le_div_of_nonneg_right hroot (by positivity)
      _ ≤ 1/b^M := div_le_div_of_nonneg_left zero_le_one
        (Real.rpow_pos_of_pos hbpos _) hgap
      _ = _ := by rw [one_div,Real.rpow_neg hbpos.le]
  have h₂ : B^(-acc) ≤ b^(-M) := by
    calc
      _ ≤ b^(-acc) := Real.rpow_le_rpow_of_nonpos hbpos hB (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  linarith

end SigmaModel.MobRadialReduction
