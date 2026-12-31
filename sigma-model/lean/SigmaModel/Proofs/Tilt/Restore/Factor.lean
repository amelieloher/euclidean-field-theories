module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import SigmaModel.Proofs.Cal.EntropyTransfer.Variation

/-!
# Kernels which read their input through a map
For TiltTerminalRestore, P2:L5767: each reference vertex kernel uses only a fixed enlargement of
the spin window. The vertex kernels depend on the spins of the window only on the set of
admissible configurations, so that the factorization is through the restriction of that set.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.TiltTerminalRestore

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A Markov kernel on a standard Borel space which depends on the input only through `r` on a
measurable set `S` with measurable image is a kernel of `r` on that set. -/
theorem exists_kernel_factor [StandardBorelSpace X] [MeasurableSpace.CountablySeparated Y]
    (κ : Kernel X Z) [IsMarkovKernel κ] {r : X → Y} (hr : Measurable r)
    {S : Set X} (hS : MeasurableSet S) (hne : S.Nonempty) (hrS : MeasurableSet (r '' S))
    (h : ∀ x ∈ S, ∀ x' ∈ S, r x = r x' → κ x = κ x') :
    ∃ g : Kernel Y Z, IsMarkovKernel g ∧ ∀ x ∈ S, κ x = g (r x) := by
  classical
  have : StandardBorelSpace S := hS.standardBorel
  have : MeasurableSpace.CountablySeparated (r '' S) :=
    MeasurableSpace.CountablySeparated.subtype_iff.mpr
      (MeasurableSpace.CountablySeparated.countably_separated.mono (fun _ h => h)
        (Set.subset_univ _))
  obtain ⟨x₀, _⟩ := hne
  let r' : S → r '' S := fun x => ⟨r x.1, Set.mem_image_of_mem r x.2⟩
  have hr' : Measurable r' := (hr.comp measurable_subtype_coe).subtype_mk
  have hsurj : Function.Surjective r' := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  choose σ hσ using hsurj
  let g₀ : r '' S → Measure Z := fun y => κ (σ y).1
  have hcomp : ∀ x : S, g₀ (r' x) = κ x.1 := fun x =>
    h _ (σ (r' x)).2 _ x.2 (congrArg Subtype.val (hσ (r' x)))
  have hg₀ : Measurable g₀ := by
    intro U hU
    have hsurj' : Function.Surjective r' := fun y => ⟨σ y, hσ y⟩
    rw [← hr'.measurableSet_preimage_iff_of_surjective hsurj']
    have he : r' ⁻¹' (g₀ ⁻¹' U) = (fun x : S => κ x.1) ⁻¹' U := by
      ext x
      simp only [Set.mem_preimage, hcomp]
    rw [he]
    exact (κ.measurable.comp measurable_subtype_coe) hU
  let G : Y → Measure Z := fun y => if hy : y ∈ r '' S then g₀ ⟨y, hy⟩ else κ x₀
  have hG : Measurable G :=
    Measurable.dite (s := r '' S) (f := g₀) (g := fun _ => κ x₀) hg₀ measurable_const hrS
  refine ⟨⟨G, hG⟩, ⟨fun y => ?_⟩, fun x hx => ?_⟩
  · change IsProbabilityMeasure (G y)
    by_cases hy : y ∈ r '' S
    · simp only [G, dite_eq_left hy, g₀]
      infer_instance
    · simp only [G, dite_eq_right hy]
      infer_instance
  · change κ x = G (r x)
    simp only [G, dite_eq_left (Set.mem_image_of_mem r hx)]
    exact (hcomp ⟨x, hx⟩).symm

/-- A kernel which reads its input through `r` on the support of two laws does not increase the
total variation of the images of the laws under `r`. -/
theorem tv_comp_le_tv_map [StandardBorelSpace X] [MeasurableSpace.CountablySeparated Y]
    (κ : Kernel X Z) [IsMarkovKernel κ] {r : X → Y} (hr : Measurable r)
    {S : Set X} (hS : MeasurableSet S) (hrS : MeasurableSet (r '' S))
    (h : ∀ x ∈ S, ∀ x' ∈ S, r x = r x' → κ x = κ x')
    (α β : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : α Sᶜ = 0) (hβ : β Sᶜ = 0) :
    Bg.tv (κ ∘ₘ α) (κ ∘ₘ β) ≤ Bg.tv (α.map r) (β.map r) := by
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · rw [he, Set.compl_empty, measure_univ] at hα
      exact (one_ne_zero hα).elim
    · exact hne
  obtain ⟨g, hg, hfac⟩ := exists_kernel_factor κ hr hS hne hrS h
  have hcomp : ∀ γ : Measure X, γ Sᶜ = 0 → κ ∘ₘ γ = g ∘ₘ (γ.map r) := by
    intro γ hγ
    have hae : ∀ᵐ x ∂γ, κ x = g.comap r hr x := by
      refine Filter.mem_of_superset (mem_ae_iff.mpr hγ) fun x hx => ?_
      simp only [Set.mem_ofPred_eq, Kernel.comap_apply, hfac x hx]
    rw [Measure.bind_congr_right hae, ← Kernel.comp_deterministic_eq_comap,
      ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
  have : IsProbabilityMeasure (α.map r) := (Measure.isProbabilityMeasure_map_iff
    hr.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (β.map r) := (Measure.isProbabilityMeasure_map_iff
    hr.aemeasurable).2 inferInstance
  rw [hcomp α hα, hcomp β hβ]
  exact CalEntropyTransfer.tv_bind_le _ _ g

end SigmaModel.TiltTerminalRestore
