module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Probability.ProductMeasure

/-!
# General lemmas on finite product measures and measurable sigma types

Used for p.cpt.history/joint (P2:L1864): marginals of a product of probability
measures along injective relabellings, products of finite sums of measures, the
rearrangement of a product of products, and measurability on `α × Σ i, β i`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.HistoryJointLaw

/-- Reading a product of probability measures along an injective relabelling. -/
lemma pi_map_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (μ : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)]
    (e : κ → ι) (he : Function.Injective e) :
    (Measure.pi μ).map (fun x k => x (e k)) = Measure.pi (fun k => μ (e k)) := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable (fun (x : ∀ i, β i) k => x (e k)) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  let t : ∀ i, Set (β i) := fun i => {y | ∀ (k : κ) (h : e k = i), h.symm ▸ y ∈ s k}
  have ht : ∀ k, t (e k) = s k := by
    intro k
    ext y
    refine ⟨fun h => h k rfl, fun h k' hk => ?_⟩
    obtain rfl := he hk
    exact h
  have hpre : (fun (x : ∀ i, β i) k => x (e k)) ⁻¹' univ.pi s = univ.pi t := by
    ext x
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h i k hk
      subst hk
      exact h k
    · intro h k
      exact ht k ▸ h (e k)
  rw [Measure.map_apply hm (.univ_pi hs), hpre, Measure.pi_pi]
  calc ∏ i, μ i (t i) = ∏ i ∈ Finset.univ.image e, μ i (t i) := by
        refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        have : t i = univ := by
          refine eq_univ_of_forall fun x k hk => ?_
          exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩) hi
        rw [this, measure_univ]
    _ = ∏ k, μ (e k) (s k) := by
        rw [Finset.prod_image he.injOn]
        exact Finset.prod_congr rfl fun k _ => by rw [ht]

/-- The same, with the relabelled coordinates grouped in blocks. -/
lemma pi_map_reindex_blocks {ι A : Type*} [Fintype ι] [Fintype A] {K : A → Type*}
    [∀ a, Fintype (K a)] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)]
    (e : ∀ a, K a → ι) (he : Function.Injective fun s : Σ a, K a => e s.1 s.2) :
    (Measure.pi μ).map (fun x a k => x (e a k)) =
      Measure.pi (fun a => Measure.pi fun k => μ (e a k)) := by
  have h1 := pi_map_reindex μ (fun s : Σ a, K a => e s.1 s.2) he
  have h2 := Measure.infinitePi_map_piCurry (fun (a : A) (k : K a) => μ (e a k))
  simp only [Measure.infinitePi_eq_pi] at h2
  have hm : Measurable (fun (x : ∀ i, β i) (s : Σ a, K a) => x (e s.1 s.2)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [← h2, ← h1, Measure.map_map (MeasurableEquiv.measurable _) hm]
  rfl

/-- A product of finite sums of measures is the sum over all choices. -/
lemma pi_finsetSum {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (κ : ∀ i, K → Measure (β i))
    [∀ i k, IsFiniteMeasure (κ i k)] :
    (Measure.pi fun i => ∑ k, κ i k) = ∑ f : ι → K, Measure.pi fun i => κ i (f i) := by
  have : ∀ i, IsFiniteMeasure (∑ k, κ i k) := fun i =>
    ⟨by
      rw [Measure.coe_finsetSum, Finset.sum_apply]
      exact ENNReal.sum_lt_top.mpr fun k _ => measure_lt_top _ _⟩
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.pi_pi]
  exact (Fintype.prod_sum fun i k => κ i k (s i)).symm

/-- A product of products is the product of the two products. -/
lemma measurePreserving_piProd {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (fun w : ∀ i, α i × β i => (fun i => (w i).1, fun i => (w i).2))
      (Measure.pi fun i => (μ i).prod (ν i)) ((Measure.pi μ).prod (Measure.pi ν)) := by
  have hm : Measurable (fun w : ∀ i, α i × β i => (fun i => (w i).1, fun i => (w i).2)) :=
    (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  refine ⟨hm, ?_⟩
  refine (Measure.FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    ((Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).prod
    (Measure.FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn)) ?_).symm
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (Measure.FiniteSpanningSetsIn.pi fun i =>
        (μ i).toFiniteSpanningSetsIn).isCountablySpanning
    · exact (Measure.FiniteSpanningSetsIn.pi fun i =>
        (ν i).toFiniteSpanningSetsIn).isCountablySpanning
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, ⟨_, ⟨t, ht, rfl⟩, rfl⟩⟩
    rw [mem_univ_pi] at hs ht
    have hpre : (fun w : ∀ i, α i × β i => (fun i => (w i).1, fun i => (w i).2)) ⁻¹'
        (univ.pi s ×ˢ univ.pi t) = univ.pi fun i => s i ×ˢ t i := by
      ext
      simp [Set.mem_pi, forall_and]
    rw [Measure.map_apply hm ((MeasurableSet.univ_pi hs).prod (MeasurableSet.univ_pi ht)),
      hpre]
    simp_rw [Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]

lemma measurable_sigmaMk {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] (i : ι) :
    Measurable (Sigma.mk i : β i → Σ i, β i) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.mp hs i

lemma measurableSet_sigma_iff {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {s : Set (Σ i, β i)} : MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

lemma measurableEmbedding_sigmaMk {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (i : ι) : MeasurableEmbedding (Sigma.mk i : β i → Σ i, β i) where
  injective := sigma_mk_injective
  measurable := measurable_sigmaMk i
  measurableSet_image' := by
    intro s hs
    rw [measurableSet_sigma_iff]
    intro j
    by_cases h : j = i
    · subst h
      rwa [sigma_mk_injective.preimage_image]
    · have : Sigma.mk j ⁻¹' (Sigma.mk (β := β) i '' s) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨y, -, hy⟩ := hx
        exact h (congrArg Sigma.fst hy).symm
      rw [this]
      exact .empty

lemma measurable_prodSigma {α γ ι : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [Countable ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : α × (Σ i, β i) → γ}
    (h : ∀ i, Measurable fun z : α × β i => f (z.1, ⟨i, z.2⟩)) : Measurable f := by
  intro s hs
  have : f ⁻¹' s = ⋃ i, Prod.map id (Sigma.mk i) ''
      ((fun z : α × β i => f (z.1, ⟨i, z.2⟩)) ⁻¹' s) := by
    ext ⟨a, i, b⟩
    simp only [mem_preimage, mem_iUnion, mem_image, Prod.exists, Prod.map_apply, id_eq,
      Prod.mk.injEq]
    constructor
    · exact fun hz => ⟨i, a, b, hz, rfl, rfl⟩
    · rintro ⟨j, a', b', hz, rfl, he⟩
      cases he
      exact hz
  rw [this]
  exact .iUnion fun i => (MeasurableEmbedding.id.prodMap
    (measurableEmbedding_sigmaMk i)).measurableSet_image.mpr (h i hs)

end SigmaModel.HistoryJointLaw
