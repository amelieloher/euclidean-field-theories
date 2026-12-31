module

public import SigmaModel.Proofs.Prob.Variance.Product

/-! Variance comparison under a bounded positive density, P2:L6143–6149. -/

public section

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace SigmaModel

private theorem reverse_measure_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} {a : ℝ} (ha : 0 < a) (h : ENNReal.ofReal a • μ ≤ ν) :
    μ ≤ (ENNReal.ofReal a)⁻¹ • ν := by
  calc
    μ = (ENNReal.ofReal a)⁻¹ • (ENNReal.ofReal a • μ) := by
      rw [smul_smul, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_smul]
    _ ≤ (ENNReal.ofReal a)⁻¹ • ν := by
      intro s
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_right (h s) _

private theorem variance_upper {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b : ℝ} (hb : 0 ≤ b) (h : ν ≤ ENNReal.ofReal b • μ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    variance f ν ≤ b * variance f μ := by
  let c := ∫ x, f x ∂μ
  have hc : MemLp (fun _ : Ω => c) 2 μ := memLp_const c
  calc
    variance f ν = variance (fun x => f x - c) ν :=
      (variance_sub_const hfν.aestronglyMeasurable c).symm
    _ ≤ ∫ x, (f x - c) ^ 2 ∂ν :=
      variance_le_expectation_sq (hfν.sub (memLp_const c)).aestronglyMeasurable
    _ ≤ ∫ x, (f x - c) ^ 2 ∂(ENNReal.ofReal b • μ) :=
      integral_mono_measure h (.of_forall fun x => sq_nonneg _)
        ((hf.sub hc).integrable_sq.smul_measure ENNReal.ofReal_ne_top)
    _ = b * variance f μ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hb,
        variance_eq_integral hf.aestronglyMeasurable.aemeasurable]
      rfl

private theorem residual_lower {Ω : Type*} [m : MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a : ℝ} (ha : 0 < a) (h : ENNReal.ofReal a • μ ≤ ν)
    (s : MeasurableSpace Ω) (hs : s ≤ m)
    {f : Ω → ℝ} (hfν : MemLp f 2 ν) :
    a * (∫ x, condVar s f μ x ∂μ) ≤ ∫ x, condVar s f ν x ∂ν := by
  let _ : MeasurableSpace Ω := m
  have ha' : (ENNReal.ofReal a)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ha)
  have hrev := reverse_measure_bound ha h
  have hf := hfν.of_measure_le_smul ha' hrev
  let g := condExp s ν f
  have hgν : MemLp g 2 ν := hfν.condExp one_le_two
  have hg := hgν.of_measure_le_smul ha' hrev
  calc
    a * (∫ x, condVar s f μ x ∂μ) ≤ a * ∫ x, (f x - g x) ^ 2 ∂μ :=
      mul_le_mul_of_nonneg_left
        (ProbVariance.integral_condVar_le_sq_error (m := m) s hs μ hf hg
          stronglyMeasurable_condExp)
        ha.le
    _ = ∫ x, (f x - g x) ^ 2 ∂(ENNReal.ofReal a • μ) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
    _ ≤ ∫ x, (f x - g x) ^ 2 ∂ν :=
      integral_mono_measure h (.of_forall fun x => sq_nonneg _) (hfν.sub hgν).integrable_sq
    _ = ∫ x, condVar s f ν x ∂ν :=
      (ProbVariance.integral_condVar_eq_residual (m := m) s hs ν f).symm

theorem ProbDensityVariance.proof : ProbDensityVariance.Stmt := by
  intro I _ X _ μ _ ν _ p a b ha hab _ hp hpbound f hfν
  have hb : 0 ≤ b := ha.le.trans hab
  have hl : ENNReal.ofReal a • Measure.pi μ ≤ ν := by
    rw [hp, ← withDensity_const]
    exact withDensity_mono (.of_forall fun x => (hpbound x).1)
  have hu : ν ≤ ENNReal.ofReal b • Measure.pi μ := by
    rw [hp, ← withDensity_const]
    exact withDensity_mono (.of_forall fun x => (hpbound x).2)
  have ha' : (ENNReal.ofReal a)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ha)
  have hf := hfν.of_measure_le_smul ha' (reverse_measure_bound ha hl)
  have hprod := ProbProductVariance.proof I X μ f hf
  have hsum : a * (∑ i, ∫ x, condVar (probOffSite X i) f (Measure.pi μ) x ∂Measure.pi μ)
      ≤ ∑ i, ∫ x, condVar (probOffSite X i) f ν x ∂ν := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      residual_lower ha hl _ (ProbVariance.offSite_le X i) hfν
  calc
    variance f ν ≤ b * variance f (Measure.pi μ) := variance_upper hb hu hf hfν
    _ ≤ b * (∑ i, ∫ x, condVar (probOffSite X i) f (Measure.pi μ) x ∂Measure.pi μ) :=
      mul_le_mul_of_nonneg_left hprod hb
    _ ≤ (b / a) * ∑ i, ∫ x, condVar (probOffSite X i) f ν x ∂ν := by
      have hh := mul_le_mul_of_nonneg_left hsum (div_nonneg hb ha.le)
      rwa [← mul_assoc, div_mul_cancel₀ _ ha.ne'] at hh

end SigmaModel

