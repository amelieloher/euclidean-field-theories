module

public import SigmaModel.Statements.Prob.Adaptive
public import SigmaModel.Statements.Prob.Kernels

/-! Integral and measurability facts for the prescribed laws at P2:L5778–5785. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Prescribed

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, MeasurableSpace (X i)]

omit [Fintype I] in
theorem measurable_patch (s : Finset I) :
    Measurable (fun p : (∀ i, X i) × (∀ i, X i) => probPatch s p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ s
  · simpa [probPatch, hi, Function.comp_def] using
      (measurable_pi_apply i).comp measurable_fst
  · simpa [probPatch, hi, Function.comp_def] using
      (measurable_pi_apply i).comp measurable_snd

omit [Fintype I] in
theorem measurable_patch_right (s : Finset I) (x : ∀ i, X i) :
    Measurable (probPatch s x) :=
  (measurable_patch s).comp (measurable_const.prodMk measurable_id)

omit [Fintype I] [∀ i, MeasurableSpace (X i)] in
theorem patch_eq_of_agree (s : Finset I) {x y : ∀ i, X i}
    (h : ∀ i ∈ s, x i = y i) : probPatch s x = probPatch s y := by
  funext z i
  by_cases hi : i ∈ s
  · simp [probPatch, hi, h i hi]
  · simp [probPatch, hi]

variable (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
  (w : (∀ i, X i) → ℝ≥0∞)

theorem withDensity_mass_regular {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (v : Y → ℝ≥0∞)
    (lo hi : ℝ≥0∞) (hlo : 0 < lo) (hhi : hi < ∞)
    (hb : ∀ y, lo ≤ v y ∧ v y ≤ hi) :
    (ν.withDensity v) Set.univ ≠ 0 ∧ (ν.withDensity v) Set.univ ≠ ∞ := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hl : lo ≤ ∫⁻ y, v y ∂ν := by
    simpa using (lintegral_mono (μ := ν) (fun y => (hb y).1) :
      (∫⁻ _y, lo ∂ν) ≤ ∫⁻ y, v y ∂ν)
  have hu : (∫⁻ y, v y ∂ν) ≤ hi := by
    simpa using (lintegral_mono (μ := ν) (fun y => (hb y).2) :
      (∫⁻ y, v y ∂ν) ≤ ∫⁻ _y, hi ∂ν)
  exact ⟨ne_of_gt (hlo.trans_le hl), ne_of_lt (hu.trans_lt hhi)⟩

theorem weight_mass (lo hi : ℝ≥0∞) (hlo : 0 < lo) (hhi : hi < ∞)
    (hb : ∀ x, lo ≤ w x ∧ w x ≤ hi) (s : Finset I) (x : ∀ i, X i) :
    (Measure.pi μ).withDensity (fun y => w (probPatch s x y)) Set.univ ≠ 0 ∧
    (Measure.pi μ).withDensity (fun y => w (probPatch s x y)) Set.univ ≠ ∞ :=
  withDensity_mass_regular (Measure.pi μ) _ lo hi hlo hhi (fun y => hb (probPatch s x y))

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem lintegral_law (hw : Measurable w) (s : Finset I) (x : ∀ i, X i)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂probPrescribedLaw μ w s x) =
      (∫⁻ y, w (probPatch s x y) ∂Measure.pi μ)⁻¹ *
        ∫⁻ y, w (probPatch s x y) * f (probPatch s x y) ∂Measure.pi μ := by
  rw [probPrescribedLaw, lintegral_map hf (measurable_patch_right s x), normalize,
    lintegral_smul_measure, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    lintegral_withDensity_eq_lintegral_mul (Measure.pi μ)
      (f := fun y => w (probPatch s x y)) (g := fun y => f (probPatch s x y))
      (hw.comp (measurable_patch_right s x)) (hf.comp (measurable_patch_right s x))]
  simp only [Pi.mul_apply]

end SigmaModel.Prescribed
