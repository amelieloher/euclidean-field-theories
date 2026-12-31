module

public import SigmaModel.Proofs.Point.HeatCells.Moments
public import SigmaModel.Proofs.Spin.Prediction.NormalizeTelescope
public import SigmaModel.Proofs.Mob.ProjectionStep.Taylor

/-! The normalization at B(r) differs from that at the cell stiffness by O(1/B), L7680. -/

public section

namespace SigmaModel.PointHeatCells

open MeasureTheory
open scoped ENNReal

noncomputable section

theorem amplitude_ratio {n l : ℕ} (hn : 3 ≤ n) {β B b D : ℝ}
    (hβ : 0 < β) (hB : 0 < B) (hb : 0 < b) (hle : b ≤ B) (hgap : B - b ≤ D) :
    let α := spinAmplitude n l β b / spinAmplitude n l β B
    0 < α ∧ α ≤ 1 ∧ 1 - α ≤ max 1 (spinNu n l) * D / B := by
  dsimp only
  have hratio : spinAmplitude n l β b / spinAmplitude n l β B = (b / B) ^ spinNu n l := by
    rw [spinAmplitude, spinAmplitude, ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hratio]
  have hx : 0 < b / B := div_pos hb hB
  have hx' : b / B ≤ 1 := (div_le_one₀ hB).2 hle
  have hν := SpinPredictionBounds.spinNu_nonneg (l := l) hn
  refine ⟨Real.rpow_pos_of_pos hx _, Real.rpow_le_one hx.le hx' hν, ?_⟩
  let ν := max 1 (spinNu n l)
  have hpow := Real.rpow_le_rpow_of_exponent_ge hx hx' (le_max_right (1 : ℝ) (spinNu n l))
  have hh := MobProjectionStepTools.rpow_unit_lipschitz (r := ν) (le_max_left _ _)
    ⟨hx.le, hx'⟩ (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)
  rw [Real.one_rpow, abs_of_nonpos (sub_nonpos.mpr
    (Real.rpow_le_one hx.le hx' (by dsimp [ν]; positivity))),
    abs_of_nonpos (sub_nonpos.mpr hx')] at hh
  rw [neg_sub, neg_sub] at hh
  refine (sub_le_sub_left hpow 1).trans (hh.trans ?_)
  rw [show 1 - b / B = (B - b) / B by field_simp, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (by dsimp [ν]; positivity))
    hB.le

theorem cellAverage_rescale {n ell l : ℕ} {S S' : ℝ} (hS : S ≠ 0) (hS' : S' ≠ 0)
    (q : Config (MobOffset ell) n) :
    cellAverage l S q = (S' / S) • cellAverage l S' q := by
  unfold cellAverage
  rw [smul_smul]
  congr 1
  rw [mul_inv_rev, mul_inv_rev]
  field_simp

/-- A scalar rescaling bounded by one increases the moment budget only by the
size of its difference from one times the reference budget. -/
theorem rescale_difference {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    {f g : Ω → E} {D M α : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hd : eLpNorm (fun q => f q - g q) 2 μ ≤ ENNReal.ofReal D)
    (hg : eLpNorm g 2 μ ≤ ENNReal.ofReal M) :
    eLpNorm (fun q => α • f q - g q) 2 μ ≤ ENNReal.ofReal (D + (1 - α) * M) := by
  have he : (fun q => α • f q - g q) =
      α • (fun q => f q - g q) + (α - 1) • g := by
    funext q
    change α • f q - g q = α • (f q - g q) + (α - 1) • g q
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [he, ENNReal.ofReal_add hD (by positivity)]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_of_nonneg hα,
    ← ofReal_norm, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hα'),
    neg_sub, ENNReal.ofReal_mul (sub_nonneg.mpr hα')]
  refine add_le_add ?_ (by gcongr)
  calc
    _ ≤ ENNReal.ofReal α * ENNReal.ofReal D := by gcongr
    _ ≤ 1 * ENNReal.ofReal D := by gcongr; exact ENNReal.ofReal_le_one.mpr hα'
    _ = _ := one_mul _

theorem rescale_length {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → E} {D α : ℝ} (hD : 0 ≤ D) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hd : eLpNorm (fun q => ‖f q‖ - 1) 2 μ ≤ ENNReal.ofReal D) :
    eLpNorm (fun q => ‖α • f q‖ - 1) 2 μ ≤ ENNReal.ofReal (D + (1 - α)) := by
  simp_rw [norm_smul, Real.norm_of_nonneg hα]
  have h := rescale_difference (μ := μ) (f := fun q => ‖f q‖)
    (g := fun _ => (1 : ℝ)) hD zero_le_one hα hα' hd
      (by rw [eLpNorm_const _ (by norm_num) (NeZero.ne μ), measure_univ]; simp)
  simpa only [smul_eq_mul, mul_one] using h

end

end SigmaModel.PointHeatCells
