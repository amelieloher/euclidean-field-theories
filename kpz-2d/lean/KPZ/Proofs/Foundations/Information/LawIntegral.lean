module

public import KPZ.Proofs.Foundations.Information.Characterization
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Integration against the discrete conditional law

The characterization on events implies a weighted identity on each atom and
hence a formula for the expectation of a function evaluated at the observed
value. These identities apply in the conditional information of
Section 9.1.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

variable {Ω α : Type} {mΩ m n : MeasurableSpace Ω}
  {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
  [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] {X : Ω → α}

public theorem lintegral_condLawDiscrete_singleton_mul (hX : Measurable[mΩ] X)
    (hm : m ≤ mΩ) (a : α) {f : Ω → ℝ≥0∞} (hf : Measurable[m] f) :
    (∫⁻ ω, condLawDiscrete μ m X ω {a} * f ω ∂μ) =
      ∫⁻ ω in X ⁻¹' {a}, f ω ∂μ := by
  obtain ⟨_, hpm, hpi⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m hm
  have hd : (μ.trim hm).withDensity (fun ω => condLawDiscrete μ m X ω {a}) =
      (μ.restrict (X ⁻¹' {a})).trim hm := by
    ext B hB
    rw [withDensity_apply _ hB, setLIntegral_trim hm (hpm {a}) hB, hpi {a} B hB,
      trim_measurableSet_eq hm hB, Measure.restrict_apply (hm B hB)]
  have hmf : Measurable[m] (fun ω => condLawDiscrete μ m X ω {a} * f ω) :=
    (hpm {a}).mul hf
  rw [← lintegral_trim hm (μ := μ) hmf]
  calc
    _ = ∫⁻ ω, f ω ∂(μ.trim hm).withDensity (fun ω => condLawDiscrete μ m X ω {a}) :=
      (lintegral_withDensity_eq_lintegral_mul (μ.trim hm) (hpm {a}) hf).symm
    _ = _ := by rw [hd, lintegral_trim hm hf]

public theorem lintegral_condLawDiscrete_eval (hX : Measurable[mΩ] X)
    (hm : m ≤ mΩ) {f : Ω → α → ℝ≥0∞} (hf : ∀ a, Measurable[m] fun ω => f ω a) :
    (∫⁻ ω, ∫⁻ a, f ω a ∂condLawDiscrete μ m X ω ∂μ) = ∫⁻ ω, f ω (X ω) ∂μ := by
  obtain ⟨_, hpm, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m hm
  simp_rw [lintegral_countable', mul_comm (f _ _)]
  have hf' (a : α) : Measurable[mΩ] (fun ω => condLawDiscrete μ m X ω {a} * f ω a) :=
    ((hpm {a}).mul (hf a)).mono hm le_rfl
  rw [lintegral_tsum (fun a => (hf' a).aemeasurable)]
  simp_rw [lintegral_condLawDiscrete_singleton_mul hX hm _ (hf _)]
  let F (a : α) : Set Ω := X ⁻¹' {a}
  have hF (a : α) : MeasurableSet[mΩ] (F a) := hX (measurableSet_singleton a)
  have hdis : Pairwise fun a b => Disjoint (F a) (F b) := by
    intro a b hab
    exact disjoint_left.2 fun ω ha hb => hab ((show X ω = a from ha).symm.trans hb)
  have hunion : (⋃ a, F a) = univ := by
    ext ω
    exact ⟨fun _ => trivial, fun _ => mem_iUnion.2 ⟨X ω, rfl⟩⟩
  have he := @lintegral_iUnion Ω α mΩ μ _ F hF hdis (fun ω => f ω (X ω))
  rw [hunion, Measure.restrict_univ] at he
  rw [he]
  refine tsum_congr fun a => lintegral_congr_ae ?_
  exact (ae_restrict_iff' (hF a)).2 (ae_of_all _ fun ω hω => by
    change X ω = a at hω
    exact (congrArg (f ω) hω).symm)

public theorem ae_condLawDiscrete_eval_ne_zero (hX : Measurable[mΩ] X) (hm : m ≤ mΩ) :
    ∀ᵐ ω ∂μ, condLawDiscrete μ m X ω {X ω} ≠ 0 := by
  classical
  obtain ⟨_, hpm, hpi⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m hm
  have ha (a : α) : ∀ᵐ ω ∂μ, X ω = a → condLawDiscrete μ m X ω {a} ≠ 0 := by
    let B : Set Ω := {ω | condLawDiscrete μ m X ω {a} = 0}
    have hB : MeasurableSet[m] B := hpm {a} (measurableSet_singleton 0)
    have hz : (∫⁻ ω in B, condLawDiscrete μ m X ω {a} ∂μ) = 0 :=
      (lintegral_eq_zero_iff' ((hpm {a}).mono hm le_rfl).aemeasurable).2
        ((ae_restrict_iff' (hm B hB)).2 (ae_of_all _ fun _ h => h))
    rw [hpi {a} B hB] at hz
    have hnull : ∀ᵐ ω ∂μ, ω ∉ B ∩ X ⁻¹' {a} := ae_iff.2 (by
      have hs : {ω | ¬ (ω ∉ B ∩ X ⁻¹' {a})} = B ∩ X ⁻¹' {a} := by
        ext ω
        exact not_not
      rwa [hs])
    exact hnull.mono fun ω hω hXa h0 => hω ⟨h0, hXa⟩
  exact (ae_all_iff.2 ha).mono fun ω hω => hω (X ω) rfl

public theorem ae_condLawDiscrete_absolutelyContinuous (hX : Measurable[mΩ] X)
    (hmn : m ≤ n) (hn : n ≤ mΩ) :
    ∀ᵐ ω ∂μ, condLawDiscrete μ n X ω ≪ condLawDiscrete μ m X ω := by
  classical
  have hm := hmn.trans hn
  obtain ⟨_, hqm, hqi⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m hm
  obtain ⟨_, hpm, hpi⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX n hn
  have ha (a : α) : ∀ᵐ ω ∂μ,
      condLawDiscrete μ m X ω {a} = 0 → condLawDiscrete μ n X ω {a} = 0 := by
    let B : Set Ω := {ω | condLawDiscrete μ m X ω {a} = 0}
    have hB : MeasurableSet[m] B := hqm {a} (measurableSet_singleton 0)
    have he (f : Ω → ℝ≥0∞) (hf : Measurable[mΩ] f) :=
      (lintegral_eq_zero_iff' (μ := μ.restrict B) hf.aemeasurable).trans (ae_restrict_iff' (hm B hB))
    have hz : (∫⁻ ω in B, condLawDiscrete μ m X ω {a} ∂μ) = 0 :=
      (he _ ((hqm {a}).mono hm le_rfl)).2 (ae_of_all _ fun _ h => h)
    rw [hqi {a} B hB, ← hpi {a} B (hmn B hB)] at hz
    exact (he _ ((hpm {a}).mono hn le_rfl)).1 hz
  filter_upwards [ae_all_iff.2 ha] with ω hω
  intro S hS
  have hs : ∀ a ∈ S, condLawDiscrete μ n X ω {a} = 0 := fun a ha =>
    hω a (measure_mono_null (singleton_subset_iff.2 ha) hS)
  rw [← Measure.sum_smul_dirac (condLawDiscrete μ n X ω), Measure.sum_apply_of_countable]
  refine ENNReal.tsum_eq_zero.2 fun a => ?_
  by_cases h : a ∈ S
  · simp [hs a h]
  · simp [Measure.dirac_apply, indicator_of_notMem h]

end KPZ
