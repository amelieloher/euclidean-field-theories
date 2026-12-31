module

public import SigmaModel.Proofs.Mob.Radial.Calibration
public import SigmaModel.Proofs.Mob.Radial.CalibrationMoment
public import SigmaModel.Proofs.Mob.Nested.Mean
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! The lower and upper moments of the averaged linear mean, L5261–L5263. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory SpinPredictionBounds SpinGrouped MobMeanProof
open scoped ENNReal NNReal

theorem amplitude_ratio_bounds (n : ℕ) (hn : 3 ≤ n) {β B B' : ℝ}
    (hβ : 0 < β) (hB : 0 < B) (hB' : 0 < B') (hle : B' ≤ B) :
    0 < mobAmplitude n β B'/mobAmplitude n β B ∧
    mobAmplitude n β B'/mobAmplitude n β B ≤ 1 ∧
    (B/2 ≤ B' → (1/2:ℝ)^spinNu n 1 ≤ mobAmplitude n β B'/mobAmplitude n β B) := by
  have hν : 0 ≤ spinNu n 1 := by
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    unfold spinNu harmonicExponent
    exact div_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (by linarith)) (by norm_num)
  have he : mobAmplitude n β B'/mobAmplitude n β B = (B'/B)^spinNu n 1 := by
    unfold mobAmplitude spinAmplitude
    rw [← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [he]
  refine ⟨Real.rpow_pos_of_pos (by positivity) _,?_,fun h => ?_⟩
  · rw [← Real.one_rpow (spinNu n 1)]
    exact Real.rpow_le_rpow (by positivity) ((div_le_one hB).2 hle) hν
  · exact Real.rpow_le_rpow (by norm_num) ((le_div_iff₀ hB).2 (by linarith)) hν

theorem mean_moment_bounds {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p)
    {f : Ω → E} (hf : StronglyMeasurable f) {C : ℝ} (hC : 0 ≤ C)
    (h : SpinLpLe μ p (fun q => ‖f q‖-1) C) :
    SpinLpLe μ p f (1+C) ∧ 1-C ≤ lpNorm f (p:ℝ≥0∞) μ := by
  have hconst : SpinLpLe μ p (fun _ : Ω => (1:ℝ)) 1 :=
    lp_bound stronglyMeasurable_const zero_le_one hp (fun _ => by norm_num)
  have hh := lp_sub_triangle hp zero_le_one hC hconst h
  have heq : (fun _ : Ω => (1:ℝ)) + (fun q => ‖f q‖-1) = fun q => ‖f q‖ := by
    funext q
    simp
  have hnorm := heq ▸ hh
  have hbound : SpinLpLe μ p f (1+C) :=
    lp_mono hf hnorm (fun _ => le_rfl)
  refine ⟨hbound,?_⟩
  have hmem : MemLp f (p:ℝ≥0∞) μ :=
    lt_of_le_of_lt hbound.2 ENNReal.ofReal_lt_top
  have he : lpNorm (fun q => ‖f q‖-1) (p:ℝ≥0∞) μ ≤ C := by
    rw [lpNorm]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2
    simpa only [ENNReal.toReal_ofReal hC] using hle
  exact lpNorm_mean_lower (by exact_mod_cast hp) hmem he

end SigmaModel.MobRadialBounds
