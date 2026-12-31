module

public import SigmaModel.Statements.Prob.Variance

/-! Conditional variance as minimal squared error, P2:L6146–6149. -/

public section

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace SigmaModel.ProbVariance

theorem offSite_le {I : Type*} (X : I → Type*) [∀ i, MeasurableSpace (X i)] (i : I) :
    probOffSite X i ≤ (inferInstance : MeasurableSpace (∀ j, X j)) :=
  measurable_iff_comap_le.mp (measurable_pi_iff.mpr fun j => measurable_pi_apply j.1)

theorem integral_condVar_eq_residual {Ω : Type*} [m : MeasurableSpace Ω]
    (s : MeasurableSpace Ω) (hs : s ≤ m) (μ : @Measure Ω m) [IsFiniteMeasure μ]
    (f : Ω → ℝ) :
    (∫ x, condVar s f μ x ∂μ) = ∫ x, (f x - condExp s μ f x) ^ 2 ∂μ :=
  integral_condExp (μ := μ) (m₀ := m) (m := s) hs

/-- Conditional expectation minimizes squared error over measurable square-integrable tests. -/
theorem integral_condVar_le_sq_error {Ω : Type*} [m : MeasurableSpace Ω]
    (s : MeasurableSpace Ω) (hs : s ≤ m) (μ : @Measure Ω m) [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hgm : StronglyMeasurable[s] g) :
    (∫ x, condVar s f μ x ∂μ) ≤ ∫ x, (f x - g x) ^ 2 ∂μ := by
  have hsub := condExp_sub (m := s) (hf.integrable one_le_two) (hg.integrable one_le_two)
  rw [condExp_of_stronglyMeasurable (μ := μ) (m₀ := m) hs hgm (hg.integrable one_le_two)] at hsub
  have hres : (∫ x, condVar s f μ x ∂μ) =
      ∫ x, condVar s (f - g) μ x ∂μ := by
    rw [integral_condVar_eq_residual (m := m) s hs μ f,
      integral_condVar_eq_residual (m := m) s hs μ (f - g)]
    apply integral_congr_ae
    filter_upwards [hsub] with x hx
    simp only [Pi.sub_apply] at hx ⊢
    rw [hx]
    ring
  rw [hres]
  calc
    (∫ x, condVar s (f - g) μ x ∂μ) ≤ ∫ x, condExp s μ ((f - g) ^ 2) x ∂μ :=
      integral_mono_ae integrable_condVar integrable_condExp
        (condVar_ae_le_condExp_sq hs (hf.sub hg))
    _ = ∫ x, (f x - g x) ^ 2 ∂μ := integral_condExp (μ := μ) (m₀ := m) (m := s) hs

end SigmaModel.ProbVariance


