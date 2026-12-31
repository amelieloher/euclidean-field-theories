module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure

/-!
# Finite product measures, for `HistoryForcedLast.Stmt` (P2:L1839–1864)

General facts: the product of finite sums of measures, marginals of finite products
of probability measures along injective index maps, currying, and the separation of
a product of pairs.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.HistoryForcedLast

/-- The product of finite sums is the sum over all choices of the products. -/
theorem pi_sum_measure {J O : Type*} [Fintype J] [DecidableEq J] [Fintype O]
    {α : J → Type*} [∀ j, MeasurableSpace (α j)] (κ : ∀ j, O → Measure (α j))
    [∀ j o, IsFiniteMeasure (κ j o)] :
    Measure.pi (fun j => Measure.sum (κ j)) =
      Measure.sum (fun c : J → O => Measure.pi fun j => κ j (c j)) := by
  have : ∀ j, IsFiniteMeasure (Measure.sum (κ j)) := fun j => by
    rw [Measure.sum_fintype]
    infer_instance
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.sum_apply _ (.univ_pi hs), tsum_fintype]
  simp only [Measure.pi_pi]
  have h : ∀ j, Measure.sum (κ j) (s j) = ∑ o, κ j o (s j) := fun j => by
    rw [Measure.sum_apply _ (hs j), tsum_fintype]
  simp only [h]
  exact (Fintype.prod_sum fun j o => κ j o (s j)).symm

/-- A marginal of a finite product of probability measures. -/
theorem pi_map_injective {ι α : Type*} [Fintype ι] [Fintype α] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : α → ι) (hf : Function.Injective f) :
    (Measure.pi μ).map (fun x a => x (f a)) = Measure.pi fun a => μ (f a) := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun (x : ∀ i, X i) (a : α) => x (f a) :=
    Measurable.of_eval fun a => measurable_pi_apply _
  rw [Measure.map_apply hm (.univ_pi hs)]
  let t : ∀ i, Set (X i) := fun i => {y | ∀ a (h : f a = i), h ▸ y ∈ s a}
  have ht : (fun (x : ∀ i, X i) (a : α) => x (f a)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, t, Set.mem_ofPred_eq]
    constructor
    · rintro h i a rfl
      exact h a
    · intro h a
      exact h (f a) a rfl
  have htf : ∀ a, t (f a) = s a := by
    intro a
    ext y
    constructor
    · intro h
      exact h a rfl
    · intro h b hb
      obtain rfl := hf hb
      exact h
  have htu : ∀ i ∉ Finset.univ.image f, t i = Set.univ := by
    intro i hi
    refine Set.eq_univ_of_forall fun y a h => ?_
    exact absurd (Finset.mem_image_of_mem f (Finset.mem_univ a)) (h ▸ hi)
  rw [ht, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))
    (fun i _ hi => by rw [htu i hi, measure_univ]), Finset.prod_image hf.injOn]
  exact Finset.prod_congr rfl fun a _ => by rw [htf]

/-- Currying a finite product of probability measures over a sigma type. -/
theorem pi_map_curry_sigma {J : Type*} [Fintype J] {α : J → Type*} [∀ j, Fintype (α j)]
    {X : ∀ j, α j → Type*} [∀ j a, MeasurableSpace (X j a)] (μ : ∀ j a, Measure (X j a))
    [∀ j a, IsProbabilityMeasure (μ j a)] :
    (Measure.pi fun q : (j : J) × α j => μ q.1 q.2).map (fun x j a => x ⟨j, a⟩) =
      Measure.pi fun j => Measure.pi fun a => μ j a := by
  have h := Measure.infinitePi_map_piCurry μ
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

/-- Finite-measure spaces of pairs: the product of products is a product of products. -/
theorem pi_prod_map {J : Type*} [Fintype J] {α β : J → Type*} [∀ j, MeasurableSpace (α j)]
    [∀ j, MeasurableSpace (β j)] (μ : ∀ j, Measure (α j)) (ν : ∀ j, Measure (β j))
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun z j => (z.1 j, z.2 j)) =
      Measure.pi fun j => (μ j).prod (ν j) := by
  have hm : Measurable fun (z : (∀ j, α j) × (∀ j, β j)) j => (z.1 j, z.2 j) :=
    Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun j => Set.image2 (· ×ˢ ·) {s : Set (α j) | MeasurableSet s}
      {t : Set (β j) | MeasurableSet t})
    (fun j => generateFrom_prod) (fun j => isPiSystem_prod)
    (fun j => ⟨fun _ => Set.univ,
      fun _ => ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, Set.univ_prod_univ⟩,
      fun _ => measure_lt_top _ _, Set.iUnion_const _⟩) fun s hs => ?_
  choose a ha b hb hab using hs
  have hs' : ∀ j, MeasurableSet (s j) := fun j => hab j ▸ (ha j).prod (hb j)
  rw [Measure.map_apply hm (.univ_pi hs')]
  have e : (fun (z : (∀ j, α j) × (∀ j, β j)) j => (z.1 j, z.2 j)) ⁻¹' Set.univ.pi s =
      Set.univ.pi a ×ˢ Set.univ.pi b := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← hab, forall_and]
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [← hab j, Measure.prod_prod]

/-- Separate the coordinates of a pair of products into the blocks `j` and the rest. -/
theorem lintegral_pi_blocks {J I K F : Type*} [Fintype J] [Fintype I] [Fintype K] [Fintype F]
    {α β : J → Type*} [∀ j, Fintype (α j)] [∀ j, Fintype (β j)]
    {X : I → Type*} {Y : K → Type*} [∀ i, MeasurableSpace (X i)] [∀ k, MeasurableSpace (Y k)]
    (μ : ∀ i, Measure (X i)) (ν : ∀ k, Measure (Y k))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ k, IsProbabilityMeasure (ν k)]
    (f : ((j : J) × α j) ⊕ F → I) (hf : Function.Injective f)
    (g : ((j : J) × β j) → K) (hg : Function.Injective g)
    (H : (∀ j, (∀ a : α j, X (f (.inl ⟨j, a⟩))) × (∀ b : β j, Y (g ⟨j, b⟩))) →
      (∀ x : F, X (f (.inr x))) → ℝ≥0∞)
    (hH : Measurable (Function.uncurry H)) :
    (∫⁻ p, ∫⁻ m, H (fun j => (fun a => p (f (.inl ⟨j, a⟩)), fun b => m (g ⟨j, b⟩)))
        (fun x => p (f (.inr x))) ∂Measure.pi ν ∂Measure.pi μ) =
      ∫⁻ q, ∫⁻ x, H x q
        ∂(Measure.pi fun j => (Measure.pi fun a => μ (f (.inl ⟨j, a⟩))).prod
          (Measure.pi fun b => ν (g ⟨j, b⟩)))
        ∂(Measure.pi fun x => μ (f (.inr x))) := by
  let A : Measure (∀ j, ∀ a : α j, X (f (.inl ⟨j, a⟩))) :=
    Measure.pi fun j => Measure.pi fun a => μ (f (.inl ⟨j, a⟩))
  let B : Measure (∀ j, ∀ b : β j, Y (g ⟨j, b⟩)) :=
    Measure.pi fun j => Measure.pi fun b => ν (g ⟨j, b⟩)
  let C : Measure (∀ x : F, X (f (.inr x))) := Measure.pi fun x => μ (f (.inr x))
  let φ : (∀ i, X i) → (∀ j, ∀ a : α j, X (f (.inl ⟨j, a⟩))) × (∀ x : F, X (f (.inr x))) :=
    fun p => (fun j a => p (f (.inl ⟨j, a⟩)), fun x => p (f (.inr x)))
  let ψ : (∀ k, Y k) → ∀ j, ∀ b : β j, Y (g ⟨j, b⟩) := fun m j b => m (g ⟨j, b⟩)
  have hφm : Measurable φ :=
    (Measurable.of_eval fun j => Measurable.of_eval fun a =>
      measurable_pi_apply _).prodMk (Measurable.of_eval fun x => measurable_pi_apply _)
  have hψm : Measurable ψ :=
    Measurable.of_eval fun j => Measurable.of_eval fun b => measurable_pi_apply _
  have hψ : (Measure.pi ν).map ψ = B := by
    have h1 := pi_map_injective ν g hg
    have h2 := pi_map_curry_sigma (J := J) (α := β) (X := fun j b => Y (g ⟨j, b⟩))
      (fun j b => ν (g ⟨j, b⟩))
    have c1 : Measurable fun (m : ∀ k, Y k) (q : (j : J) × β j) => m (g q) :=
      Measurable.of_eval fun q => measurable_pi_apply _
    have c2 : Measurable fun (x : ∀ q : (j : J) × β j, Y (g q)) j (b : β j) => x ⟨j, b⟩ :=
      Measurable.of_eval fun j => Measurable.of_eval fun b => measurable_pi_apply _
    have h1' : (Measure.pi ν).map (fun m (q : (j : J) × β j) => m (g q)) =
        Measure.pi fun q : (j : J) × β j => ν (g ⟨q.1, q.2⟩) := h1
    change _ = Measure.pi fun j => Measure.pi fun b => ν (g ⟨j, b⟩)
    rw [← h2, ← h1', Measure.map_map c2 c1]
    rfl
  have hφ : (Measure.pi μ).map φ = A.prod C := by
    have h1 := pi_map_injective μ f hf
    have h2 := (measurePreserving_sumPiEquivProdPi (X := fun s => X (f s))
      (fun s => μ (f s))).map_eq
    have h3 := pi_map_curry_sigma (J := J) (α := α) (X := fun j a => X (f (.inl ⟨j, a⟩)))
      (fun j a => μ (f (.inl ⟨j, a⟩)))
    have c1 : Measurable fun (p : ∀ i, X i) s => p (f s) :=
      Measurable.of_eval fun s => measurable_pi_apply _
    have c3 : Measurable
        fun (x : ∀ q : (j : J) × α j, X (f (.inl q))) j (a : α j) => x ⟨j, a⟩ :=
      Measurable.of_eval fun j => Measurable.of_eval fun a => measurable_pi_apply _
    have e : φ = Prod.map (fun x j a => x ⟨j, a⟩) id ∘
        (MeasurableEquiv.sumPiEquivProdPi fun s => X (f s)) ∘ fun p s => p (f s) := rfl
    have h3' : (Measure.pi fun q : (j : J) × α j => μ (f (.inl q))).map
        (fun x j a => x ⟨j, a⟩) = A := h3
    rw [e, ← Measure.map_map (c3.prodMap measurable_id)
      ((MeasurableEquiv.sumPiEquivProdPi fun s => X (f s)).measurable.comp c1),
      ← Measure.map_map (MeasurableEquiv.sumPiEquivProdPi fun s => X (f s)).measurable c1,
      h1, h2, ← Measure.map_prod_map _ _ c3 measurable_id, h3', Measure.map_id]
  have hAB : (A.prod B).map (fun z j => (z.1 j, z.2 j)) =
      Measure.pi fun j => (Measure.pi fun a => μ (f (.inl ⟨j, a⟩))).prod
        (Measure.pi fun b => ν (g ⟨j, b⟩)) :=
    pi_prod_map _ _
  have hz : Measurable fun (z : (∀ j, ∀ a : α j, X (f (.inl ⟨j, a⟩))) ×
      (∀ j, ∀ b : β j, Y (g ⟨j, b⟩))) j => (z.1 j, z.2 j) :=
    Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
  let G : ((∀ j, ∀ a : α j, X (f (.inl ⟨j, a⟩))) × (∀ x : F, X (f (.inr x)))) → ℝ≥0∞ :=
    fun z => ∫⁻ b, H (fun j => (z.1 j, b j)) z.2 ∂B
  have hH' : Measurable fun w : (((∀ j, ∀ a : α j, X (f (.inl ⟨j, a⟩))) ×
      (∀ x : F, X (f (.inr x)))) × (∀ j, ∀ b : β j, Y (g ⟨j, b⟩))) =>
      H (fun j => (w.1.1 j, w.2 j)) w.1.2 :=
    hH.comp ((hz.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))
  have hG : Measurable G := hH'.lintegral_prod_right'
  calc (∫⁻ p, ∫⁻ m, H (fun j => (fun a => p (f (.inl ⟨j, a⟩)), fun b => m (g ⟨j, b⟩)))
          (fun x => p (f (.inr x))) ∂Measure.pi ν ∂Measure.pi μ)
      = ∫⁻ p, G (φ p) ∂Measure.pi μ := by
        refine lintegral_congr fun p => ?_
        have hp : Measurable fun b : ∀ j, ∀ a : β j, Y (g ⟨j, a⟩) =>
            H (fun j => ((φ p).1 j, b j)) (φ p).2 :=
          hH'.comp ((measurable_const (a := φ p)).prodMk measurable_id)
        simp only [G, ← hψ]
        exact (lintegral_map hp hψm).symm
    _ = ∫⁻ z, G z ∂(A.prod C) := by rw [← hφ, lintegral_map hG hφm]
    _ = ∫⁻ q, ∫⁻ a, G (a, q) ∂A ∂C := lintegral_prod_symm' G hG
    _ = _ := by
        refine lintegral_congr fun q => ?_
        have hq : Measurable fun x => H x q :=
          hH.comp (measurable_id.prodMk measurable_const)
        rw [← hAB, lintegral_map hq hz]
        exact (lintegral_prod _ (hq.comp hz).aemeasurable).symm

end SigmaModel.HistoryForcedLast
