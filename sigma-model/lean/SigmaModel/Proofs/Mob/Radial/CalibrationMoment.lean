module

public import SigmaModel.Proofs.Mob.Radial.Magnitude
public import SigmaModel.Proofs.Mob.Radial.CellMoments
public import SigmaModel.Proofs.Spin.Prediction.MomentBounds

/-! Calibration at moment two, L5164–L5166 and L5263. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory SpinPredictionBounds SpinGrouped
open scoped ENNReal NNReal

/-- Polynomial growth turns high moments of the length error into a moment of
the radial test error of order one inverse stiffness. -/
theorem radial_moment {n : ℕ} {Ψ : Amb n → Amb n} {ψ : ℝ → ℝ}
    (hΨ : MobRadialTest Ψ ψ) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ 1 ≤ m ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (p : ℝ≥0) (_hp : 1 ≤ p) (f : Ω → Amb n) (_hf : StronglyMeasurable f)
        (W : ℝ) (_hW : 0 ≤ W) (_hW₁ : W ≤ 1),
        SpinLpLe μ (m*p) (fun q => ‖f q‖-1) W →
        SpinLpLe μ p (fun q => Ψ (f q)-ψ 1 • f q) (C*W) := by
  obtain ⟨C,hC,d,hg⟩ := radial_growth_powers hΨ
  let m := d+1
  refine ⟨2*C,m,by positivity,by dsimp [m]; omega,?_⟩
  intro Ω _ μ _ p hp f hf W hW hW₁ hlen
  let z := fun q => |‖f q‖-1|
  have hz : StronglyMeasurable z := (hf.norm.sub stronglyMeasurable_const).norm
  have hz₀ q : 0 ≤ z q := abs_nonneg _
  have hzm : SpinLpLe μ (m*p) z W := by
    refine ⟨hz,?_⟩
    exact (eLpNorm_norm _ hlen.1.aestronglyMeasurable).le.trans hlen.2
  have hzp : SpinLpLe μ p z W := by
    refine ⟨hz,?_⟩
    apply le_trans (eLpNorm_le_eLpNorm_of_exponent_le ?_) hzm.2
    norm_cast
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ m by omega))
  have hpow := lp_mono_power μ p m (by omega) z hz₀ hz
    (fun q => z q ^ m) (hz.pow _) 1 W zero_le_one hW
    (fun q => by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),one_mul]) hzm
  have hpow' : SpinLpLe μ p (fun q => z q ^ m) W :=
    ⟨hpow.1,hpow.2.trans (ENNReal.ofReal_le_ofReal (by
      rw [one_mul]
      simpa using pow_le_pow_of_le_one hW hW₁ (show 1 ≤ m by omega)))⟩
  have h := lp_sub_triangle hp hW hW hzp hpow'
  have hf' : StronglyMeasurable (fun q => Ψ (f q)-ψ 1 • f q) := by
    change StronglyMeasurable ((Ψ ∘ f) - ψ 1 • f)
    exact (hΨ.1.comp hf.measurable).stronglyMeasurable.sub (hf.const_smul _)
  have hmajor : SpinLpLe μ p (C • (z+fun q => z q^m)) (C*(W+W)) :=
    lp_scale hC h
  have h' := lp_mono hf' hmajor (fun q => hg (f q))
  exact ⟨h'.1,h'.2.trans (ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl))⟩

end SigmaModel.MobRadialBounds
