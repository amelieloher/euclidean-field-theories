module

public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Normalising a path law after a reveal

The original law is a harmless fallback on the exceptional samples where the tilted
mass is zero or infinite. On its positive finite set the normalisation is exactly
the one in Steps 1 and 2 of the proof of Lemma 8.5.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

/-- Weighting a probability measure by a nonnegative function and renormalising. -/
@[expose] public noncomputable def reweightedLaw {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ≥0∞) : Measure X :=
  let Z := ∫⁻ x, w x ∂μ
  if Z = 0 ∨ Z = ⊤ then μ else Z⁻¹ • μ.withDensity w

public theorem reweightedLaw_probability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (w : X → ℝ≥0∞) :
    IsProbabilityMeasure (reweightedLaw μ w) := by
  dsimp only [reweightedLaw]
  split_ifs with h
  · infer_instance
  · push Not at h
    constructor
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ENNReal.inv_mul_cancel h.1 h.2]

private theorem reweightedLaw_cancel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ≥0∞) (Z : ℝ≥0∞) (hZ : Z = ∫⁻ x, w x ∂μ)
    (hZ0 : Z ≠ 0) (hZt : Z ≠ ⊤) :
    Z • reweightedLaw μ w = μ.withDensity w := by
  unfold reweightedLaw
  rw [← hZ, ite_eq_right (not_or_intro hZ0 hZt), ← smul_assoc, smul_eq_mul,
    ENNReal.mul_inv_cancel hZ0 hZt, one_smul]

public theorem reweightedLaw_lintegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {w : X → ℝ≥0∞} (hw : Measurable w)
    (Z : ℝ≥0∞) (hZ : Z = ∫⁻ x, w x ∂μ) (hZ0 : Z ≠ 0) (hZt : Z ≠ ⊤)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂reweightedLaw μ w) = (∫⁻ x, w x * f x ∂μ) / Z := by
  unfold reweightedLaw
  rw [← hZ, ite_eq_right (not_or_intro hZ0 hZt), lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ hw hf, div_eq_mul_inv, mul_comm]
  rfl

public theorem measurable_reweightedLaw {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (K : Kernel Ω X) [IsMarkovKernel K] {w : Ω × X → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun ω => reweightedLaw (K ω) (fun x => w (ω, x))) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let Z (ω : Ω) := ∫⁻ x, w (ω, x) ∂K ω
  have hZ : Measurable Z := hw.lintegral_kernel_prod_right'
  have hwt : Measurable (fun ω => ∫⁻ x in A, w (ω, x) ∂K ω) := by
    have hc : MeasurableSet (Prod.snd ⁻¹' A : Set (Ω × X)) := measurable_snd hA
    have h := (hw.indicator hc).lintegral_kernel_prod_right' (κ := K)
    have he (ω : Ω) :
        (∫⁻ x, (Prod.snd ⁻¹' A).indicator w (ω, x) ∂K ω) = ∫⁻ x in A, w (ω, x) ∂K ω := by
      rw [← lintegral_indicator hA]
      apply lintegral_congr
      intro x
      by_cases h : x ∈ A <;> simp [Set.indicator, h]
    simpa only [he] using h
  have hc : MeasurableSet {ω | Z ω = 0 ∨ Z ω = ⊤} :=
    (measurableSet_eq_fun hZ measurable_const).union (measurableSet_eq_fun hZ measurable_const)
  have he (ω : Ω) : reweightedLaw (K ω) (fun x => w (ω, x)) A =
      if Z ω = 0 ∨ Z ω = ⊤ then K ω A else (Z ω)⁻¹ * (∫⁻ x in A, w (ω, x) ∂K ω) := by
    change (if Z ω = 0 ∨ Z ω = ⊤ then K ω else (Z ω)⁻¹ • (K ω).withDensity (fun x => w (ω, x))) A = _
    split_ifs
    · rfl
    · rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA]
  simp_rw [he]
  exact (Kernel.measurable_coe K hA).piecewise hc (hZ.inv.mul hwt)

/-- The square of the one-path normalizer cancels the normalizers on both
independently sampled paths, giving Step 2 of the proof of Lemma 8.5 on pairs. -/
public theorem reweightedLaw_prod_cancel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {w : X → ℝ≥0∞} (hw : Measurable w)
    (Z : ℝ≥0∞) (hZ : Z = ∫⁻ x, w x ∂μ) (hZ0 : Z ≠ 0) (hZt : Z ≠ ⊤) :
    Z ^ 2 • (reweightedLaw μ w).prod (reweightedLaw μ w) =
      (μ.prod μ).withDensity (fun p => w p.1 * w p.2) := by
  let ν := reweightedLaw μ w
  have _ : IsProbabilityMeasure ν := reweightedLaw_probability μ w
  have he : Z • ν = μ.withDensity w := reweightedLaw_cancel μ w Z hZ hZ0 hZt
  have hfin : IsFiniteMeasure (Z • ν) := ⟨by
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact hZt.lt_top⟩
  have _ : IsFiniteMeasure (μ.withDensity w) := he ▸ hfin
  change _ • ν.prod ν = _
  rw [← prod_withDensity hw hw, ← he, Measure.prod_smul_left, Measure.prod_smul_right,
    ← smul_assoc, smul_eq_mul, pow_two]

end KPZ.Removal
