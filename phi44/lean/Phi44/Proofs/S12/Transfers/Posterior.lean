module

public import Phi44.Statements.Foundations.S12.Existence
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Phi44.Proofs.S1314.TwoGrad.KernelContraction

/-!
# Iterated conditional laws at every field

The backward kernel represents the nested conditional means in
Proposition 12.3, paper lines 4084 and 4092–4096.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs.Transfers

variable (Ch : ObservationChain)

/-- All later-field kernels are jointly measurable in their conditioning field. -/
public theorem measurable_stepLawUp
    (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
    (e d : ℕ) (h : e + d ≤ Ch.M + 1) :
    Measurable (Ch.stepLawUp e d h) := by
  induction d with
  | zero => exact Measure.measurable_dirac
  | succ d ih =>
    exact (Measure.measurable_bind' (ih (by omega))).comp (hK _ (by omega))

variable
  (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
  (hDom : ∀ e d (h : e + (d + 1) ≤ Ch.M + 1) φ,
      IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h φ) ∧
        ∃ K : ℝ≥0∞, K < ∞ ∧ Ch.stepLawUp e (d + 1) h φ ≤ K • Ch.extLaw e)

include hDom in
public theorem posterior_probability (e d : ℕ) (h : e + d ≤ Ch.M + 1)
    (φ : TorusField (Ch.extSide (e + d))) : IsProbabilityMeasure (Ch.stepLawUp e d h φ) := by
  cases d with
  | zero => change IsProbabilityMeasure (Measure.dirac φ); infer_instance
  | succ d => exact (hDom e d h φ).1

include hDom in
public theorem posterior_memLp (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    {F : TorusField (Ch.extSide e) → ℂ} (hF : MemLp F 2 (Ch.extLaw e))
    (φ : TorusField (Ch.extSide (e + (d + 1)))) : MemLp F 2 (Ch.stepLawUp e (d + 1) h φ) := by
  obtain ⟨K, hK', hle⟩ := (hDom e d h φ).2
  exact hF.of_measure_le_smul hK'.ne hle

include hDom in
public theorem posterior_aemeasurable (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    {F : TorusField (Ch.extSide e) → ℝ≥0∞} (hF : AEMeasurable F (Ch.extLaw e))
    (φ : TorusField (Ch.extSide (e + (d + 1)))) : AEMeasurable F (Ch.stepLawUp e (d + 1) h φ) := by
  obtain ⟨K, _, hle⟩ := (hDom e d h φ).2
  exact hF.mono_ac ((Measure.absolutelyContinuous_of_le hle).trans Measure.smul_absolutelyContinuous)

include hK hDom in
/-- The nonnegative conditional mean equals the lower integral against the
posterior at every field. -/
public theorem condSq_eq_posterior (e d : ℕ) (h : e + d ≤ Ch.M + 1)
    {F : TorusField (Ch.extSide e) → ℝ≥0∞} (hF : AEMeasurable F (Ch.extLaw e))
    (φ : TorusField (Ch.extSide (e + d))) :
    Ch.condSqUp e d h F φ = ∫⁻ ψ, F ψ ∂Ch.stepLawUp e d h φ := by
  induction d with
  | zero => exact (lintegral_dirac φ F).symm
  | succ d ih =>
    simp only [ObservationChain.condSqUp, ObservationChain.stepLawUp]
    rw [Measure.lintegral_bind (measurable_stepLawUp Ch hK e d (by omega)).aemeasurable
      (posterior_aemeasurable Ch hDom e d h hF φ)]
    exact lintegral_congr (ih (by omega))

include hK hDom in
/-- The Bochner conditional mean equals the integral against the posterior.
The input lies in the square-integrable domain at every field. -/
public theorem condExp_eq_posterior (e d : ℕ) (h : e + d ≤ Ch.M + 1)
    {F : TorusField (Ch.extSide e) → ℂ} (hF : MemLp F 2 (Ch.extLaw e))
    (φ : TorusField (Ch.extSide (e + d))) :
    Ch.condExpUp e d h F φ = ∫ ψ, F ψ ∂Ch.stepLawUp e d h φ := by
  induction d with
  | zero => exact (integral_dirac F φ).symm
  | succ d ih =>
    let P : Kernel _ _ := ⟨Ch.stepLawUp e d (by omega), measurable_stepLawUp Ch hK e d (by omega)⟩
    let : IsMarkovKernel P := ⟨posterior_probability Ch hDom e d (by omega)⟩
    have hν : IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h φ) := (hDom e d h φ).1
    have hInt : Integrable F (Ch.stepLawUp e (d + 1) h φ) :=
      (posterior_memLp Ch hDom e d h hF φ).integrable (by norm_num)
    change Integrable F ((P ∘ₖ Kernel.const Unit (Ch.stepLaw (e + d) (by omega) φ)) ()) at hInt
    rw [ObservationChain.condExpUp, show Ch.stepLawUp e (d + 1) h φ =
        (P ∘ₖ Kernel.const Unit (Ch.stepLaw (e + d) (by omega) φ)) () from rfl,
      Kernel.integral_comp hInt]
    exact integral_congr_ae (ae_of_all _ (ih (by omega)))

end Phi44.Proofs.Transfers
