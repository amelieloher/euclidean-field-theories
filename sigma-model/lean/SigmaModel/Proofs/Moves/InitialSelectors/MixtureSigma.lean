module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Mark spaces of a finite list of candidates

The mark space of a rule made from finitely many candidates is the disjoint union of the mark
spaces of the candidates, with the uniform weights on the candidates (P2:L1708, "discrete
choices use uniform probability"). Mathlib has the topology and the measurable structure of
`Σ i, α i`; this file adds what `MoveRule.IsSelector` and `RulePatchMap.rulesAgree` ask.
Shared by all selector constructions of P2:L1583–1769.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MovesMixture

variable {ι ι' : Type*} {α : ι → Type*} {α' : ι' → Type*}

section Measurable

variable [∀ i, MeasurableSpace (α i)]

theorem measurable_sigmaMk (i : ι) : Measurable (Sigma.mk i : α i → Σ i, α i) :=
  Measurable.of_le_map (iInf_le (fun j => MeasurableSpace.map (Sigma.mk j) _) i)

theorem measurableSet_sigma_iff {s : Set (Σ i, α i)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) := by
  refine ⟨fun h i => measurable_sigmaMk i h, fun h => ?_⟩
  change MeasurableSet[⨅ j, MeasurableSpace.map (Sigma.mk j) _] s
  rw [MeasurableSpace.measurableSet_iInf]
  exact h

theorem measurableEmbedding_sigmaMk (i : ι) :
    MeasurableEmbedding (Sigma.mk i : α i → Σ i, α i) := by
  refine ⟨sigma_mk_injective, measurable_sigmaMk i, fun {s} hs => ?_⟩
  rw [measurableSet_sigma_iff]
  intro j
  by_cases h : j = i
  · subst h
    rwa [Set.preimage_image_eq _ sigma_mk_injective]
  · have : Sigma.mk j ⁻¹' (Sigma.mk i '' s) = (∅ : Set (α j)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, -, hy⟩
      exact h (congrArg Sigma.fst hy).symm
    rw [this]
    exact MeasurableSet.empty

/-- A function of a mark and a second argument is measurable if it is so on every candidate. -/
theorem measurable_sigma_prod [Countable ι] {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] {f : (Σ i, α i) × β → γ}
    (h : ∀ i, Measurable fun p : α i × β => f (⟨i, p.1⟩, p.2)) : Measurable f := by
  intro t ht
  have he : f ⁻¹' t = ⋃ i, Prod.map (Sigma.mk i) id ''
      ((fun p : α i × β => f (⟨i, p.1⟩, p.2)) ⁻¹' t) := by
    ext ⟨⟨i, a⟩, b⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Prod.exists, Prod.map_apply,
      id_eq, Prod.mk.injEq]
    constructor
    · intro hf
      exact ⟨i, a, b, hf, rfl, rfl⟩
    · rintro ⟨j, a', b', hf, h1, rfl⟩
      rw [h1] at hf
      exact hf
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    ((measurableEmbedding_sigmaMk i).prodMap MeasurableEmbedding.id).measurableSet_image.mpr
      (h i ht)

end Measurable

theorem borelSpace_sigma [Countable ι] [∀ i, TopologicalSpace (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, BorelSpace (α i)] : BorelSpace (Σ i, α i) := by
  refine ⟨le_antisymm (fun s hs => ?_) (MeasurableSpace.generateFrom_le fun s hs => ?_)⟩
  · have he : s = ⋃ i, Sigma.mk i '' (Sigma.mk i ⁻¹' s) := by
      ext ⟨i, a⟩
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨i, a, h, rfl⟩
      · rintro ⟨j, b, h, hb⟩
        rwa [hb] at h
    rw [measurableSet_sigma_iff] at hs
    rw [he]
    refine @MeasurableSet.iUnion _ _ (borel _) _ _ fun i => ?_
    let : MeasurableSpace (Σ i, α i) := borel _
    have : BorelSpace (Σ i, α i) := ⟨rfl⟩
    exact (Topology.IsClosedEmbedding.sigmaMk (i := i)).measurableEmbedding.measurableSet_image.mpr
      (hs i)
  · rw [measurableSet_sigma_iff]
    exact fun i => (hs.preimage continuous_sigmaMk).measurableSet

/-! ### Reindexing the candidates -/

section Congr

variable [∀ i, TopologicalSpace (α i)] [∀ i, TopologicalSpace (α' i)]

/-- Reindex the candidates and map each mark space. -/
@[expose] def sigmaHomeomorph (σ : ι ≃ ι') (e : ∀ i, α i ≃ₜ α' (σ i)) :
    (Σ i, α i) ≃ₜ Σ i, α' i :=
  (Equiv.sigmaCongr σ fun i => (e i).toEquiv).toHomeomorphOfContinuousOpen
    (continuous_sigma fun i => continuous_sigmaMk.comp (e i).continuous)
    (isOpenMap_sigma.mpr fun i => isOpenMap_sigmaMk.comp (e i).isOpenMap)

@[simp]
theorem sigmaHomeomorph_mk (σ : ι ≃ ι') (e : ∀ i, α i ≃ₜ α' (σ i)) (i : ι) (a : α i) :
    sigmaHomeomorph σ e ⟨i, a⟩ = ⟨σ i, e i a⟩ := rfl

end Congr

/-! ### The uniform mixture of the mark laws -/

section Law

variable [Fintype ι] [Fintype ι'] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (α' i)]

/-- Uniform choice of a candidate, then its mark law. -/
@[expose] noncomputable def mixtureLaw (ν : ∀ i, Measure (α i)) : Measure (Σ i, α i) :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, (ν i).map (Sigma.mk i)

theorem isProbabilityMeasure_mixtureLaw [Nonempty ι] (ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (ν i)] : IsProbabilityMeasure (mixtureLaw ν) := by
  constructor
  have h : ∀ i, (ν i).map (Sigma.mk i : α i → Σ i, α i) Set.univ = 1 := fun i => by
    rw [Measure.map_apply (measurable_sigmaMk i) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  simp only [mixtureLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, h,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

theorem integral_mixtureLaw (ν : ∀ i, Measure (α i)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Σ i, α i) → E} (h : ∀ i, Integrable (fun a => f ⟨i, a⟩) (ν i)) :
    ∫ z, f z ∂mixtureLaw ν = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ∫ a, f ⟨i, a⟩ ∂ν i := by
  have hi : ∀ i ∈ Finset.univ, Integrable f ((ν i).map (Sigma.mk i)) := fun i _ =>
    (measurableEmbedding_sigmaMk i).integrable_map_iff.mpr (h i)
  rw [mixtureLaw, integral_smul_measure, integral_finsetSum_measure hi]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun i _ => (measurableEmbedding_sigmaMk i).integral_map _

theorem measurePreserving_mixtureLaw [∀ i, TopologicalSpace (α i)]
    [∀ i, TopologicalSpace (α' i)] [∀ i, BorelSpace (α i)] [∀ i, BorelSpace (α' i)]
    {ν : ∀ i, Measure (α i)} {ν' : ∀ i, Measure (α' i)} (σ : ι ≃ ι')
    (e : ∀ i, α i ≃ₜ α' (σ i)) (h : ∀ i, MeasurePreserving (e i) (ν i) (ν' (σ i))) :
    MeasurePreserving (sigmaHomeomorph σ e) (mixtureLaw ν) (mixtureLaw ν') := by
  have := borelSpace_sigma (α := α)
  have := borelSpace_sigma (α := α')
  have hm : Measurable (sigmaHomeomorph σ e) := (sigmaHomeomorph σ e).continuous.measurable
  refine ⟨hm, ?_⟩
  have h1 : ∀ i, ((ν i).map (Sigma.mk i)).map (sigmaHomeomorph σ e) =
      (ν' (σ i)).map (Sigma.mk (σ i)) := fun i => by
    rw [Measure.map_map hm (measurable_sigmaMk i), ← (h i).map_eq,
      Measure.map_map (measurable_sigmaMk (σ i)) (h i).measurable]
    rfl
  unfold mixtureLaw
  rw [Measure.map_smul _ hm.aemeasurable, ← Fintype.card_congr σ]
  congr 1
  rw [← Measure.sum_fintype, ← Measure.sum_fintype, Measure.map_sum hm.aemeasurable]
  simp only [h1]
  rw [Measure.sum_fintype, Measure.sum_fintype]
  exact Equiv.sum_comp σ fun i => (ν' i).map (Sigma.mk i)

end Law

end SigmaModel.MovesMixture
