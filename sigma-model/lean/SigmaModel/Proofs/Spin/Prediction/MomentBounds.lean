module

public import SigmaModel.Proofs.Spin.Prediction.Basic
public import SigmaModel.Proofs.Spin.Contraction.SourceCutoff
public import SigmaModel.Proofs.Spin.Linear.Value
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
public import SigmaModel.Proofs.Spin.Cutoff.Profile

/-!
# Moments of the cutoff remainder
L3402 and L3535. The uncut seminorm and the moments of the centred size give
the two value bounds on the final remainder.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory Bg SpinContraction
open scoped ENNReal NNReal

theorem cutoff_value_bound {n m : ℕ} {S : Finset Lattice} {b J K C : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o : S} {F : (S → Amb n) → E} (hb : 1 < b) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hvalue : ∀ q : Config S n, spinGood b 3 q →
      ENNReal.ofReal ‖F (ambientConfig q)‖ ≤
        ENNReal.ofReal C * spinSize o b J q ^ (m + 1) * ENNReal.ofReal K)
    (q : Config S n) :
    ‖spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) • F (ambientConfig q)‖ ≤
      C * K * (spinSize o b J q).toReal ^ (m + 1) := by
  obtain ⟨_, _, hχ⟩ := RescaledCutoff.proof 0
  have hr := SpinCutoffBounds.cutoff_range (b := b) (hχ 1 2 (by norm_num)).2.1
    (ambientConfig q)
  by_cases hq : spinGood b 3 q
  · rw [norm_smul, Real.norm_of_nonneg hr.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans ?_
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*K),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (size_finite o b J q)]
    exact (hvalue q hq).trans_eq (by ac_rfl)
  · rw [cutoff_bad hb q hq, zero_smul, norm_zero]
    positivity

theorem lp_mono_power {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (p : ℝ≥0) (m : ℕ) (hm : 0 < m)
    (s : Ω → ℝ) (hs : ∀ q, 0 ≤ s q) (hsm : StronglyMeasurable s)
    (F : Ω → E) (hF : StronglyMeasurable F) (C W : ℝ) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hval : ∀ q, ‖F q‖ ≤ C * s q ^ m)
    (hsize : SpinLpLe μ (m * p) s W) :
    SpinLpLe μ p F (C * W ^ m) := by
  refine ⟨hF, ?_⟩
  have hp : eLpNorm (fun q => s q ^ m) (p : ℝ≥0∞) μ =
      eLpNorm s ((m * p : ℝ≥0) : ℝ≥0∞) μ ^ m := by
    simpa only [Real.norm_eq_abs, fun q => abs_of_nonneg (hs q), Real.rpow_natCast,
      ENNReal.rpow_natCast, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.ofReal_natCast,
      mul_comm (↑p : ℝ≥0∞)] using
      (eLpNorm_norm_rpow s hsm.aestronglyMeasurable (show 0 < (m : ℝ) by exact_mod_cast hm) :
        eLpNorm (fun q => ‖s q‖ ^ (m : ℝ)) (p : ℝ≥0∞) μ = _)
  have hmono : eLpNorm F (p : ℝ≥0∞) μ ≤
      eLpNorm (C • fun q => s q ^ m) (p : ℝ≥0∞) μ :=
    eLpNorm_mono_real hF.aestronglyMeasurable hval
  refine hmono.trans ?_
  rw [eLpNorm_const_smul, hp, Real.enorm_of_nonneg hC,
    ENNReal.ofReal_mul hC, ENNReal.ofReal_pow hW]
  exact mul_le_mul_right (pow_le_pow_left' hsize.2 m) _

end SigmaModel.SpinPredictionBounds
