module

public import YMFlow.M1.Proofs.CondLaw.Disint
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Resolvent.Resolvent05

/-!
# CondLaw, helper: Bochner integrals and conditional expectations (Statement 6.7(a), last clauses)

The kernel `V ↦ P̃_V`, `fullJoint.map swap = law ⊗ₘ P̃`, the Bochner disintegration and the conditional
expectation `E[Ψ | U_{m+1}] = 𝓔_V[Ψ(·,V)]` for the triple and for the pair.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.CondLaw

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem isProbabilityMeasure_fullJoint (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    IsProbabilityMeasure (F.fullJoint m hm1) := by
  haveI := Lib.Misc.isProbabilityMeasure_law F m hm1.prev
  haveI : IsProbabilityMeasure ((F.law m hm1.prev).prod ((noiseField N (F.side (m + 1)) (F.βs m)).prod
    (omegaLaw (F.side (m + 1))))) := inferInstance
  exact Measure.isProbabilityMeasure_map (Lib.Misc.measurable_phi F m hm1).aemeasurable

theorem fullJoint_swap (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) :
    (F.fullJoint m hm1).map Prod.swap = (F.law (m + 1) hm1) ⊗ₘ Lib.Misc.condKer F m hm1 := by
  haveI := Lib.Misc.isProbabilityMeasure_law F (m + 1) hm1
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have := disint_lintegral hl hr F m hm1 (fun p => f (p.2, p.1)) (hf.comp measurable_swap)
  rw [Measure.lintegral_compProd hf, lintegral_map hf measurable_swap]
  exact this

theorem integral_disint (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) (g : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ)
    (hg : Measurable g) (hb : ∃ C, ∀ p, |g p| ≤ C) :
    ∫ p, g p ∂(F.fullJoint m hm1) =
      ∫ V, (∫ q, g (q, V) ∂(F.condLaw m hm1 V)) ∂(F.law (m + 1) hm1) := by
  haveI := Lib.Misc.isProbabilityMeasure_law F (m + 1) hm1
  haveI := isProbabilityMeasure_fullJoint F m hm1
  obtain ⟨C, hC⟩ := hb
  have hgs : Measurable fun y : F.Coarse m × (F.Fine m × Ω (F.side (m + 1))) => g (y.2, y.1) :=
    hg.comp measurable_swap
  have h1 : ∫ y, g (y.2, y.1) ∂((F.fullJoint m hm1).map Prod.swap) = ∫ p, g p ∂(F.fullJoint m hm1) := by
    rw [integral_map measurable_swap.aemeasurable hgs.aestronglyMeasurable]
    rfl
  rw [← h1, fullJoint_swap hl hr F m hm1]
  haveI : IsProbabilityMeasure ((F.law (m + 1) hm1) ⊗ₘ Lib.Misc.condKer F m hm1) := inferInstance
  rw [Measure.integral_compProd]
  · rfl
  · exact Integrable.of_bound hgs.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC _)

theorem abs_integral_condLaw_le (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (g : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ) (C : ℝ) (hC : ∀ p, |g p| ≤ C)
    (V : F.Coarse m) : |∫ q, g (q, V) ∂(F.condLaw m hm1 V)| ≤ C := by
  haveI := Lib.Misc.isProbabilityMeasure_condLaw F m hm1 V
  have := norm_integral_le_of_norm_le_const (μ := F.condLaw m hm1 V) (f := fun q => g (q, V)) (C := C)
    (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hC _)
  simpa using this

/-- `E[f | C] = h(C)` once the integrals over the sets `{C ∈ T}` agree. -/
theorem condExp_snd_ae {α C : Type} [MeasurableSpace α] [MeasurableSpace C]
    (ρ : Measure (α × C)) [IsFiniteMeasure ρ] (f : α × C → ℝ) (h : C → ℝ)
    (hf : Integrable f ρ) (hh : Measurable h) (hB : ∃ B, ∀ V, |h V| ≤ B)
    (hset : ∀ T, MeasurableSet T →
      ∫ x in Prod.snd ⁻¹' T, f x ∂ρ = ∫ x in Prod.snd ⁻¹' T, h x.2 ∂ρ) :
    condExp (MeasurableSpace.comap Prod.snd inferInstance) ρ f =ᵐ[ρ] fun x => h x.2 := by
  obtain ⟨B, hB⟩ := hB
  have hhs : Measurable fun x : α × C => h x.2 := hh.comp measurable_snd
  have hint : Integrable (fun x : α × C => h x.2) ρ :=
    Integrable.of_bound hhs.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (measurable_snd.comap_le) hf
    (fun s _ _ => hint.integrableOn) (fun s hs _ => ?_) ?_).symm
  · obtain ⟨T, hT, rfl⟩ := hs
    exact (hset T hT).symm
  · exact ((hh.comp (comap_measurable Prod.snd)).stronglyMeasurable).aestronglyMeasurable

theorem fullJoint_map_snd (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    (F.fullJoint m hm1).map Prod.snd = F.law (m + 1) hm1 := by
  rw [← F.jointLaw_snd m hm1, Flow.jointLaw, Flow.fullJoint,
    Measure.map_map measurable_snd (F.measurable_pairMap m hm1),
    Measure.map_map measurable_snd (Lib.Misc.measurable_phi F m hm1)]
  rfl

theorem setIntegral_triple (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) (g : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ)
    (hg : Measurable g) (hb : ∃ C, ∀ p, |g p| ≤ C) (T : Set (F.Coarse m)) (hT : MeasurableSet T) :
    ∫ x in Prod.snd ⁻¹' T, g x ∂(F.fullJoint m hm1) =
      ∫ x in Prod.snd ⁻¹' T, (∫ q, g (q, x.2) ∂(F.condLaw m hm1 x.2)) ∂(F.fullJoint m hm1) := by
  haveI := Lib.Misc.isProbabilityMeasure_law F (m + 1) hm1
  haveI := isProbabilityMeasure_fullJoint F m hm1
  obtain ⟨C, hC⟩ := hb
  have hTs : MeasurableSet (Prod.snd ⁻¹' T : Set ((F.Fine m × Ω (F.side (m + 1))) × F.Coarse m)) :=
    measurable_snd hT
  have hgT : Measurable ((Prod.snd ⁻¹' T).indicator g) := hg.indicator hTs
  have h1 := integral_disint hl hr F m hm1 _ hgT ⟨C, fun p => by
    by_cases h : p ∈ Prod.snd ⁻¹' T
    · rw [Set.indicator_of_mem h]; exact hC p
    · rw [Set.indicator_of_notMem h, abs_zero]; exact (abs_nonneg _).trans (hC p)⟩
  have h2 : ∀ V, ∫ q, (Prod.snd ⁻¹' T).indicator g (q, V) ∂(F.condLaw m hm1 V) =
      T.indicator (fun V => ∫ q, g (q, V) ∂(F.condLaw m hm1 V)) V := by
    intro V
    by_cases h : V ∈ T
    · rw [Set.indicator_of_mem h]
      exact integral_congr_ae (Filter.Eventually.of_forall fun q => Set.indicator_of_mem (a := (q, V)) h g)
    · rw [Set.indicator_of_notMem h]
      have : ∀ q, (Prod.snd ⁻¹' T).indicator g (q, V) = 0 := fun q =>
        Set.indicator_of_notMem (a := (q, V)) h g
      simp [this]
  simp_rw [h2] at h1
  rw [← integral_indicator hTs, h1, ← integral_indicator hTs]
  have h3 : ∀ x : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m,
      (Prod.snd ⁻¹' T).indicator (fun x => ∫ q, g (q, x.2) ∂(F.condLaw m hm1 x.2)) x =
        T.indicator (fun V => ∫ q, g (q, V) ∂(F.condLaw m hm1 V)) x.2 := by
    intro x
    by_cases h : x.2 ∈ T
    · rw [Set.indicator_of_mem (show x ∈ Prod.snd ⁻¹' T from h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (show x ∉ Prod.snd ⁻¹' T from h), Set.indicator_of_notMem h]
  simp_rw [h3]
  have hm : Measurable (T.indicator fun V => ∫ q, g (q, V) ∂(F.condLaw m hm1 V)) :=
    (Lib.Misc.measurable_integral_condLaw F m hm1 g hg).indicator hT
  rw [← fullJoint_map_snd F m hm1, integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]

end YMFlow.M1.CondLaw
