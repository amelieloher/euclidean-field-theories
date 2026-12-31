module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# σ-algebras completed by the null sets

The paths of the observations are continuous only almost surely. After a change on a null set they are continuous, and are measurable for the σ-algebras completed by the null sets. Independence
and vanishing conditional means pass to the completions. The last lemma is the measurability of a time integral for a sub-σ-algebra.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter

namespace Phi44Eps.Proofs.ChainEquation

variable {Ω E : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω} {P : Measure Ω} {m₁ m₂ : MeasurableSpace Ω}

/-- The sets of `m` that differ from a set of `m₁` by a null set. -/
@[expose, instance_reducible] def completed {m : MeasurableSpace Ω} (P : Measure Ω) (m₁ : MeasurableSpace Ω) : MeasurableSpace Ω := eventuallyMeasurableSpace m₁ (ae P) ⊓ m

theorem measurableSet_completed {A : Set Ω} : MeasurableSet[completed P m₁] A ↔ (∃ C, MeasurableSet[m₁] C ∧ A =ᵐ[P] C) ∧ MeasurableSet[m] A :=
  MeasurableSpace.measurableSet_inf

theorem completed_le : completed P m₁ ≤ m := inf_le_right

theorem le_completed (h : m₁ ≤ m) : m₁ ≤ completed P m₁ := fun A hA => measurableSet_completed.2 ⟨⟨A, hA, .refl _ _⟩, h A hA⟩

theorem completed_mono (h : m₁ ≤ m₂) : completed P m₁ ≤ completed P m₂ := fun _ hA => by
  obtain ⟨⟨C, hC, hAC⟩, hA'⟩ := measurableSet_completed.1 hA
  exact measurableSet_completed.2 ⟨⟨C, h C hC, hAC⟩, hA'⟩

/-- A change on a null set. -/
theorem measurable_completed {f f' : Ω → E} (hf : Measurable[m₁] f) (h : f' =ᵐ[P] f) (hf' : Measurable[m] f') : Measurable[completed P m₁] f' := fun D hD =>
  measurableSet_completed.2 ⟨⟨f ⁻¹' D, hf hD, h.preimage D⟩, hf' hD⟩

/-- A change on a null set of a function that is measurable for the completion. -/
theorem measurable_completed_congr {f f' : Ω → E} (hf : Measurable[completed P m₁] f) (h : f' =ᵐ[P] f) (hf' : Measurable[m] f') : Measurable[completed P m₁] f' := fun D hD => by
  obtain ⟨⟨C, hC, hAC⟩, -⟩ := measurableSet_completed.1 (hf hD)
  exact measurableSet_completed.2 ⟨⟨C, hC, (h.preimage D).trans hAC⟩, hf' hD⟩

theorem indep_completed (h : Indep m₁ m₂ P) : Indep (completed P m₁) (completed P m₂) P := by
  rw [Indep_iff] at h ⊢
  intro A A' hA hA'
  obtain ⟨⟨C, hC, hAC⟩, -⟩ := measurableSet_completed.1 hA
  obtain ⟨⟨C', hC', hAC'⟩, -⟩ := measurableSet_completed.1 hA'
  rw [measure_congr hAC, measure_congr hAC', measure_congr (hAC.inter hAC'), h C C' hC hC']

/-- A vanishing conditional mean. -/
theorem condExp_completed [IsFiniteMeasure P] (h₁ : m₁ ≤ m) {f : Ω → ℝ} (hf : Integrable f P) (h : P[f | m₁] =ᵐ[P] 0) : P[f | completed P m₁] =ᵐ[P] 0 := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq completed_le hf (fun _ _ _ => integrableOn_zero) (fun A hA _ => ?_) aestronglyMeasurable_zero
  obtain ⟨⟨C, hC, hAC⟩, -⟩ := measurableSet_completed.1 hA
  rw [setIntegral_congr_set (f := f) hAC, ← setIntegral_condExp h₁ hf hC, integral_congr_ae (ae_restrict_of_ae h)]
  simp

/-- The time integral of a continuous process is measurable for every σ-algebra for which the process is. -/
theorem measurable_integral {Ω : Type*} [MeasurableSpace Ω] {F : ℝ → Ω → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ∀ ω, Continuous fun u => F u ω) (hF : ∀ u ∈ Icc a b, Measurable (F u)) :
    Measurable fun ω => ∫ u in a..b, F u ω := by
  let F' : ℝ → Ω → ℝ := fun u => F (max a (min u b))
  have h1 : Measurable (Function.uncurry F') :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (hc ω).comp (by fun_prop : Continuous fun u : ℝ => max a (min u b))) fun u => hF _ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have h2 : (fun ω => ∫ u in a..b, F u ω) = fun ω => ∫ u in Ioc a b, F' u ω := by
    funext ω
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp only [F', min_eq_left hu.2, max_eq_right hu.1.le]
  rw [h2]
  exact (h1.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc a b))).measurable

end Phi44Eps.Proofs.ChainEquation
