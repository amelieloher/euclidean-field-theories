module

public import SigmaModel.Defs.Spin.Prediction
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Integrating the divergence residual

L3364–L3371. The exceptional set term, the deterministic residual and
the finite collection of input score errors can be bounded separately.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.SpinDivergence

theorem residual_lp {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0) (hp : 1 ≤ p)
    (err : Ω → ℝ) (herr : StronglyMeasurable err)
    (S : Set Ω) (hS : MeasurableSet S) (C E B : ℝ)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (δ : ℝ) (hδ : 0 ≤ δ) (htail : (μ S) ^ ((p : ℝ)⁻¹) ≤ ENNReal.ofReal δ)
    (f : I → Ω → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hf : ∀ i, SpinLpLe μ p (f i) a)
    (h : ∀ q, |err q| ≤ S.indicator (fun _ => C) q + E + B*∑ i, |f i q|) :
    SpinLpLe μ p err (C*δ + E + B*(Fintype.card I)*a) := by
  classical
  let v := fun q => S.indicator (fun _ => C) q
  let w := fun q => ∑ i, |f i q|
  let A := fun q => v q+E+B*w q
  have hv : StronglyMeasurable v := stronglyMeasurable_const.indicator hS
  have hweq : w = ∑ i, (fun q => |f i q|) := by
    funext q
    simp [w,Finset.sum_apply]
  have hw : StronglyMeasurable w := by
    rw [hweq]
    exact Finset.stronglyMeasurable_sum _ fun i _ => by
      simpa only [Real.norm_eq_abs] using (hf i).1.norm
  have hA : StronglyMeasurable A := (hv.add stronglyMeasurable_const).add (hw.const_smul B)
  have hA₀ (q : Ω) : 0 ≤ A q := by
    have hq : 0 ≤ v q := Set.indicator_nonneg (fun _ _ => hC) _
    have hwq : 0 ≤ w q := Finset.sum_nonneg fun i _ => abs_nonneg _
    dsimp only [A]; positivity
  have hp' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp')
  have hvnorm : eLpNorm v (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (C*δ) := by
    unfold v
    rw [eLpNorm_indicator_const hS.nullMeasurableSet hp0 ENNReal.coe_ne_top,
      ENNReal.coe_toReal, one_div, Real.enorm_of_nonneg hC, ENNReal.ofReal_mul hC]
    gcongr
  have henorm : eLpNorm (fun _ : Ω => E) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal E := by
    simpa only [Real.enorm_of_nonneg hE,measure_univ,ENNReal.one_rpow,mul_one] using
      (eLpNorm_const E hp0 (NeZero.ne μ)).le
  have hwnorm : eLpNorm w (p : ℝ≥0∞) μ ≤ ENNReal.ofReal ((Fintype.card I)*a) := by
    have hsum := eLpNorm_sum_le (μ := μ) (p := (p : ℝ≥0∞))
      (s := Finset.univ) (f := fun i q => |f i q|) hp'
    rw [hweq]
    refine hsum.trans ?_
    have hnorm (i : I) : eLpNorm (fun q => |f i q|) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal a := by
      simpa only [Real.norm_eq_abs] using
        (eLpNorm_norm _ (hf i).1.aestronglyMeasurable).le.trans (hf i).2
    refine (Finset.sum_le_sum fun i _ => hnorm i).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hmul : eLpNorm (fun q => B*w q) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (B*(Fintype.card I)*a) := by
    change eLpNorm (B • w) _ _ ≤ _
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg hB,mul_assoc,ENNReal.ofReal_mul hB]
    gcongr
  refine ⟨herr,?_⟩
  have hm : eLpNorm err (p : ℝ≥0∞) μ ≤ eLpNorm A (p : ℝ≥0∞) μ := by
    apply eLpNorm_mono_ae herr.aestronglyMeasurable
    exact ae_of_all _ fun q => by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hA₀ q)]
      exact h q
  refine hm.trans ?_
  change eLpNorm ((v + fun _ => E) + B • w) _ _ ≤ _
  have hadd : eLpNorm (v + fun _ => E) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (C*δ) + ENNReal.ofReal E :=
    (eLpNorm_add_le hp').trans (add_le_add hvnorm henorm)
  refine ((eLpNorm_add_le hp').trans (add_le_add hadd hmul)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) hE,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

end SigmaModel.SpinDivergence
