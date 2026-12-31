module

public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec09a.Deficit
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# The polynomial upper bound on the growth size

Combine the second moment in Lemma 8.6 and the deficit bound in Lemma 9.3, as used
in Steps 2 and 3 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.LongFlat

private theorem centeredLpNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : MemLp F 2 P) :
    (eLpNorm (fun ω => F ω - ∫ w, F w ∂P) 2 P).toReal = Real.sqrt (variance F P) := by
  let G : Ω → ℝ := fun ω => F ω - ∫ w, F w ∂P
  have hG : MemLp G 2 P := hF.sub (memLp_const _)
  change (eLpNorm G 2 P).toReal = _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hG.aestronglyMeasurable, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, variance, evariance, G]

/-- The uniform upper bound `Â(t) ≤ K t^(3/5)` for real `t ≥ 2`. -/
theorem polynomialHatGrowthSize (hrough : RoughBounds.Stmt) (hdef : Deficit.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ t : ℝ, 2 ≤ t →
      hatGrowthSize η d v P ξ t ≤ K * t ^ (3 / 5 : ℝ) := by
  obtain ⟨_, Cp, _, hCp, hrough⟩ := hrough η Cw hCw
  obtain ⟨C, hC, hdef⟩ := hdef η Cw hCw
  refine ⟨1 + Cp 2 + C, by linarith [hCp 2], ?_⟩
  intro Ω _ P _ ξ hξ d v hw t ht
  let F := twoEndedHeight η d v ξ 0 t 0 0
  have h0t : 0 + 2 ≤ t := by simpa only [zero_add] using ht
  have hF : MemLp F 2 P := Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le
    le_top Ω P ξ hξ.toIsWhiteNoise 0 t h0t 0 0 2 ENNReal.ofNat_ne_top
  have hn := (hrough d v hw.toWindow ⊤ le_top le_top Ω P ξ hξ 0 t h0t 0 0).2.2 2 (by norm_num)
  have hn' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  have hv : Real.sqrt (variance F P) ≤ Cp 2 * Real.sqrt t := by
    simpa only [ENNReal.ofReal_ofNat, sub_zero, F, centeredLpNorm hF,
      ENNReal.toReal_ofReal (mul_nonneg (hCp 2).le (Real.sqrt_nonneg t))] using hn'
  have hD := ((hdef Ω P ξ hξ d v hw).2.2.2.2.1 t ht).2
  have htp : 1 ≤ t ^ (3 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hsqrt : Real.sqrt t ≤ t ^ (3 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [hatGrowthSize]
  apply max_le
  · have hh := mul_le_mul_of_nonneg_left hsqrt (hCp 2).le
    have hc := mul_nonneg hC.le (show 0 ≤ t ^ (3 / 5 : ℝ) by positivity)
    change 1 + Real.sqrt (variance F P) ≤ _
    nlinarith only [hh, htp, hc, hv]
  · have hc := mul_nonneg (hCp 2).le (show 0 ≤ t ^ (3 / 5 : ℝ) by positivity)
    nlinarith only [hD, htp, hc]

end KPZ.LongFlat
