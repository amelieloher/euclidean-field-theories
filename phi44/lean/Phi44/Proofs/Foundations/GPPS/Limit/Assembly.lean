module

public import Phi44.Proofs.Foundations.GPPS.Limit.BlockCode
public import Phi44.Proofs.Foundations.GPPS.Limit.ObserveLimit
import Phi44.Proofs.Foundations.GPPS.Limit.DiscreteLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # The probability measure of the infinite mixed current -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Classical

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private def LatticeBond (e : Edge (Option Site)) : Prop :=
  ∃ (x : Site) (k : Fin 4), e = s(some x, some (x + unitVec k))

private abbrev Bond := {e : Edge (Option Site) // LatticeBond e}
private abbrev Index := Bond ⊕ Site
private abbrev Value : Index → Type := Sum.elim (fun _ => ℕ × ℕ) (fun _ => BlockCode)
private abbrev Sample := (i : Index) → Value i

private noncomputable local instance : Encodable Bond := Encodable.ofCountable _
private local instance (i : Index) : MeasurableSpace (Value i) := by
  cases i
  · exact (inferInstance : MeasurableSpace (ℕ × ℕ))
  · exact (inferInstance : MeasurableSpace BlockCode)
private local instance (i : Index) : TopologicalSpace (Value i) := ⊥
private local instance (i : Index) : DiscreteTopology (Value i) := discreteTopology_bot _
private local instance (i : Index) : DiscreteMeasurableSpace (Value i) := by
  cases i
  · exact (inferInstance : DiscreteMeasurableSpace (ℕ × ℕ))
  · exact (inferInstance : DiscreteMeasurableSpace BlockCode)
private local instance (i : Index) : Countable (Value i) := by
  cases i
  · exact (inferInstance : Countable (ℕ × ℕ))
  · exact (inferInstance : Countable BlockCode)
private local instance (i : Index) : SecondCountableTopology (Value i) := inferInstance

private noncomputable def encodePair (q : TangledPair Site) : Sample
  | .inl e => (q.1.1 e, q.1.2 e)
  | .inr x => encodeBlock (q.2 x)

private noncomputable def decodePair (z : Sample) : TangledPair Site :=
  ((fun e => if he : LatticeBond e then (z (.inl ⟨e, he⟩)).1 else 0,
    fun e => if he : LatticeBond e then (z (.inl ⟨e, he⟩)).2 else 0),
    fun x => decodeBlock (z (.inr x)))

private theorem measurable_encodePair : Measurable encodePair := by
  apply Measurable.of_eval
  rintro (e | x)
  · have h₁ : Measurable (fun q : TangledPair Site => q.1.1 e.val) :=
      (measurable_pi_apply e.val).comp (measurable_fst.comp measurable_fst)
    have h₂ : Measurable (fun q : TangledPair Site => q.1.2 e.val) :=
      (measurable_pi_apply e.val).comp (measurable_snd.comp measurable_fst)
    exact h₁.prodMk h₂
  · have h : Measurable (fun q : TangledPair Site => q.2 x) :=
      (measurable_pi_apply x).comp measurable_snd
    exact measurable_encodeBlock.comp h

private theorem measurable_decodePair : Measurable decodePair := by
  apply Measurable.prodMk
  · apply Measurable.prodMk
    · apply Measurable.of_eval
      intro e
      by_cases he : LatticeBond e
      · have hb : Measurable fun z : Sample => z (.inl ⟨e, he⟩) :=
          measurable_pi_apply (X := Value) (.inl ⟨e, he⟩)
        have hc : Measurable (fun z : Sample => (z (.inl ⟨e, he⟩)).1) :=
          measurable_fst.comp hb
        simpa only [decodePair, dite_eq_left he] using hc
      · simpa only [decodePair, dite_eq_right he] using (measurable_const (a := (0 : ℕ)))
    · apply Measurable.of_eval
      intro e
      by_cases he : LatticeBond e
      · have hb : Measurable fun z : Sample => z (.inl ⟨e, he⟩) :=
          measurable_pi_apply (X := Value) (.inl ⟨e, he⟩)
        have hc : Measurable (fun z : Sample => (z (.inl ⟨e, he⟩)).2) :=
          measurable_snd.comp hb
        simpa only [decodePair, dite_eq_left he] using hc
      · simpa only [decodePair, dite_eq_right he] using (measurable_const (a := (0 : ℕ)))
  · exact Measurable.of_eval fun x =>
      (measurable_of_countable decodeBlock).comp (measurable_pi_apply (X := Value) (.inr x))

private theorem exists_small_compl {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (Q : Measure α) [IsFiniteMeasure Q] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Finset α, Q (↑B : Set α)ᶜ ≤ ε := by
  classical
  let : Encodable α := Encodable.ofCountable _
  let K (n : ℕ) := {x : α | Encodable.encode x < n}
  have hK (n : ℕ) : (K n).Finite :=
    by simpa only [K, Set.preimage, Finset.mem_coe, Finset.mem_range] using
      ((Finset.range n).finite_toSet.preimage (Encodable.encode_injective (α := α)).injOn)
  have he : (⋂ n, (K n)ᶜ) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff, K, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    exact ⟨fun h => h (Encodable.encode x + 1) (Nat.lt_succ_self _), False.elim⟩
  have ht := tendsto_measure_iInter_atTop (μ := Q)
    (fun n => (hK n).measurableSet.compl.nullMeasurableSet)
    (fun n m hnm => compl_subset_compl.mpr (fun x hx => Nat.lt_of_lt_of_le hx hnm))
    ⟨0, measure_ne_top Q _⟩
  rw [he, measure_empty] at ht
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 ε hε).exists
  change Q (K n)ᶜ < ε at hn
  exact ⟨(hK n).toFinset, by simpa only [Set.Finite.coe_toFinset] using hn.le⟩

private theorem uniform_coordinate_tight {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α]
    (P : ℕ → ProbabilityMeasure X) (f : X → α) (hf : Measurable f)
    {ε : ℝ≥0∞} (hε : 0 < ε) (h : ∃ K : Finset α, ∀ᶠ n in atTop,
      (P n : Measure X) {x | f x ∉ K} ≤ ε) :
    ∃ K : Finset α, ∀ n, (P n : Measure X) {x | f x ∉ K} ≤ ε := by
  classical
  obtain ⟨K, hK⟩ := h
  obtain ⟨R, hR⟩ := eventually_atTop.mp hK
  choose L hL using fun n : Fin R => exists_small_compl ((P n.val).map f : Measure α) hε
  refine ⟨K ∪ Finset.univ.biUnion L, fun n => ?_⟩
  by_cases hn : R ≤ n
  · refine (measure_mono (t := {x | f x ∉ K}) ?_).trans (hR n hn)
    intro x hx hk
    exact hx (Finset.mem_union_left _ hk)
  · let i : Fin R := ⟨n, Nat.lt_of_not_ge hn⟩
    have hh := hL i
    change ((P n : Measure X).map f) (↑(L i) : Set α)ᶜ ≤ ε at hh
    rw [Measure.map_apply hf ((L i).finite_toSet.measurableSet.compl)] at hh
    refine (measure_mono (t := f ⁻¹' (↑(L i) : Set α)ᶜ) ?_).trans hh
    intro x hx hk
    exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hk⟩))

private noncomputable def edgeProjection (F : Finset Index) : Finset (Edge (Option Site)) :=
  (F.toList.filterMap (Sum.elim (fun e => some e.val) (fun _ => none))).toFinset

private noncomputable def siteProjection (F : Finset Index) : Finset Site :=
  (F.toList.filterMap (Sum.elim (fun _ => none) some)).toFinset

private theorem mem_edgeProjection {F : Finset Index} {e : Edge (Option Site)} :
    e ∈ edgeProjection F ↔ ∃ b : Bond, Sum.inl b ∈ F ∧ b.val = e := by
  simp only [edgeProjection, List.mem_toFinset, List.mem_filterMap, Finset.mem_toList, Sum.exists]
  simp

private theorem mem_siteProjection {F : Finset Index} {x : Site} :
    x ∈ siteProjection F ↔ Sum.inr x ∈ F := by
  simp [siteProjection, List.mem_filterMap, Sum.exists]

private theorem latticeBond_ordinary {e : Edge (Option Site)} (h : LatticeBond e) :
    ∃ x y : Site, x ≠ y ∧ e = s(some x, some y) := by
  obtain ⟨x, k, rfl⟩ := h
  exact ⟨x, x + unitVec k, ne_of_mem_latticeNeighbours ((mem_latticeNeighbours x _).mpr ⟨k, Or.inl rfl⟩), rfl⟩

private theorem atom_preimage_tendsto
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt) (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (F : Finset Index) (a : (i : F) → Value i.val) :
    ∃ b : ℝ≥0∞, b ≤ 1 ∧ Tendsto
      (fun r => mixedLaw g lam ρ r (encodePair ⁻¹' cylinder F {a})) atTop (𝓝 b) := by
  classical
  let S := siteProjection F
  let G := edgeProjection F ∪ S.biUnion latticeIncident
  let A : Set BarePair := {q | ∀ b : Bond, ∀ hb : Sum.inl b ∈ F, (q.1 b.val, q.2 b.val) = a ⟨Sum.inl b, hb⟩}
  let T (x : Site) : Set BlockMatrix := {M | ∀ hx : Sum.inr x ∈ F, encodeBlock M = a ⟨Sum.inr x, hx⟩}
  have hG : ∀ e ∈ G, ∃ x y : Site, x ≠ y ∧ e = s(some x, some y) := by
    intro e he'
    rcases Finset.mem_union.mp he' with h | h
    · obtain ⟨b, _, rfl⟩ := mem_edgeProjection.mp h
      exact latticeBond_ordinary b.property
    · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp h
      exact lattice_incident_ordinary hx
  have hA (p q : BarePair) (hpq : ∀ e ∈ G, p.1 e = q.1 e ∧ p.2 e = q.2 e) : p ∈ A ↔ q ∈ A := by
    change (∀ (b : Bond) (hb : Sum.inl b ∈ F), (p.1 b.val, p.2 b.val) = a ⟨Sum.inl b, hb⟩) ↔
      (∀ (b : Bond) (hb : Sum.inl b ∈ F), (q.1 b.val, q.2 b.val) = a ⟨Sum.inl b, hb⟩)
    refine forall_congr' fun b => forall_congr' fun hb => ?_
    have h := hpq b.val (Finset.mem_union_left _ (mem_edgeProjection.mpr ⟨b, hb, rfl⟩))
    rw [h.1, h.2]
  have hGS : ∀ x ∈ S, latticeIncident x ⊆ G := by
    intro x hx e he'
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, he'⟩)
  have hT (x : Site) (hx : x ∈ S) : MeasurableSet (T x) := by
    have he' : Sum.inr x ∈ F := mem_siteProjection.mp hx
    have hh : T x = encodeBlock ⁻¹' {a ⟨Sum.inr x, he'⟩} := by
      ext M
      exact ⟨fun h => h he', fun h _ => h⟩
    rw [hh]
    exact measurable_encodeBlock (measurableSet_singleton _)
  have hset : encodePair ⁻¹' cylinder F {a} =
      {q | q.1 ∈ A ∧ ∀ x ∈ S, q.2 x ∈ T x} := by
    ext q
    change (F.restrict (encodePair q) = a) ↔ (q.1 ∈ A ∧ ∀ x ∈ S, q.2 x ∈ T x)
    constructor
    · intro h
      exact ⟨fun b hb => congrFun h ⟨Sum.inl b, hb⟩, fun x _ hx => congrFun h ⟨Sum.inr x, hx⟩⟩
    · rintro ⟨h₁, h₂⟩
      funext i
      obtain ⟨i, hi⟩ := i
      cases i with
      | inl b => exact h₁ b hi
      | inr x => exact h₂ x (mem_siteProjection.mpr hi) hi
  rw [hset]
  exact mixed_law_observation_tendsto he hm hext hfkg hfree hg lam hρ G hG A hA S hGS T hT

private theorem cylinder_decode {E : Set (TangledPair Site)} (hE : IsCurrentCylinder E) :
    ∃ (F : Finset Index) (S : Set ((i : F) → Value i.val)), decodePair ⁻¹' E = cylinder F S := by
  classical
  obtain ⟨G, X, h⟩ := hE
  let L (e : Edge (Option Site)) : Finset Index := if he : LatticeBond e then {Sum.inl ⟨e, he⟩} else ∅
  let F : Finset Index := G.biUnion L ∪ X.image Sum.inr
  let S := F.restrict '' (decodePair ⁻¹' E)
  refine ⟨F, S, ?_⟩
  ext z
  constructor
  · intro hz
    exact ⟨z, hz, rfl⟩
  · rintro ⟨w, hw, hwz⟩
    have hh (i : Index) (hi : i ∈ F) : w i = z i := congrFun hwz ⟨i, hi⟩
    apply (h (decodePair w) (decodePair z) ?_ ?_).mp hw
    · intro e he
      by_cases hl : LatticeBond e
      · have hb : Sum.inl (⟨e, hl⟩ : Bond) ∈ F :=
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, by simp [L, hl]⟩)
        have hq := hh (Sum.inl (⟨e, hl⟩ : Bond)) hb
        exact ⟨by simp only [decodePair, dite_eq_left hl, hq],
          by simp only [decodePair, dite_eq_left hl, hq]⟩
      · simp only [decodePair, dite_eq_right hl, and_self]
    · intro x hx
      have hb : Sum.inr x ∈ F := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
      exact congrArg decodeBlock (hh (Sum.inr x) hb)

private theorem law_decode_encode_eventual {g lam : ℝ} {ρ : TanglingFamily}
    {E : Set (TangledPair Site)} (hE : MeasurableSet E) (hc : IsCurrentCylinder E) :
    ∀ᶠ r in atTop, mixedLaw g lam ρ r ((decodePair ∘ encodePair) ⁻¹' E) = mixedLaw g lam ρ r E := by
  classical
  obtain ⟨F, S, hF⟩ := hc
  let H := F.filter fun e => ¬ LatticeBond e
  have hh : ∀ᶠ r in atTop, ∀ e ∈ H, latticeCoupling (box r) (plusBoundary r) e = 0 :=
    (eventually_all_finset H).mpr fun e he => eventually_zero_off_lattice e (Finset.mem_filter.mp he).2
  filter_upwards [hh] with r hr
  rw [mixed_law_apply_atoms r ((measurable_decodePair.comp measurable_encodePair) hE),
    mixed_law_apply_atoms r hE]
  congr 1
  apply tsum_congr fun n => tsum_congr fun m => tsum_congr fun τ => ?_
  by_cases hn : currentWeight g lam (box r) true (latticeCoupling (box r) (plusBoundary r)) 0 n = 0
  · simp [hn]
  by_cases hm : currentWeight g lam (box r) false (latticeCoupling (box r) (plusBoundary r)) 0 m = 0
  · simp [hm]
  let q := labelTanglings (box r) n m 0 0 τ
  have hq : q ∈ (decodePair ∘ encodePair) ⁻¹' E ↔ q ∈ E := by
    apply hF (decodePair (encodePair q)) q
    · intro e he
      by_cases hl : LatticeBond e
      · simp [decodePair, encodePair, hl]
      · have hz := hr e (show e ∈ H from Finset.mem_filter.mpr ⟨he, hl⟩)
        have hp : n e = 0 := by
          by_contra hc
          exact hn (current_weight_zero_of_coupling_zero hc hz)
        have hf : m e = 0 := by
          by_contra hc
          exact hm (current_weight_zero_of_coupling_zero hc hz)
        change (if hl' : LatticeBond e then (encodePair q (.inl ⟨e, hl'⟩)).1 else 0) = n e ∧
          (if hl' : LatticeBond e then (encodePair q (.inl ⟨e, hl'⟩)).2 else 0) = m e
        simp only [dite_eq_right hl, hp, hf, and_self]
    · intro x _
      exact labelTanglings_encode_decode τ x
  have hq' : labelTanglings (box r) n m 0 0 τ ∈ (decodePair ∘ encodePair) ⁻¹' E ↔
      labelTanglings (box r) n m 0 0 τ ∈ E := hq
  simp only [hq']

/-- Existence of the mixed law with convergence on the
cylinders, including those that inspect entire matrices at finitely many
sites. The finite code is used to apply discrete product compactness. -/
public theorem mixed_current_limit_exists
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt) (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) :
    ∃ P : Measure (TangledPair Site), IsMixedCurrentLimit g lam ρ P := by
  classical
  let R (r : ℕ) : ProbabilityMeasure (TangledPair Site) :=
    ⟨mixedLaw g lam ρ r, (mixed_law_is_probability he hg lam hρ r).2.2.2.2⟩
  let P (r : ℕ) : ProbabilityMeasure Sample := (R r).map encodePair
  have ht (i : Index) (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ K : Finset (Value i), ∀ r,
      (P r : Measure Sample) {z | z i ∉ K} ≤ ε := by
    have hf : Measurable fun q => encodePair q i := (measurable_pi_apply i).comp measurable_encodePair
    have hh : ∃ K : Finset (Value i), ∀ᶠ r in atTop,
        (R r : Measure (TangledPair Site)) {q | encodePair q i ∉ K} ≤ ε := by
      cases i with
      | inl e =>
        obtain ⟨N, hN⟩ := mixed_law_finite_edge_truncation he hm hext hfkg hfree hg lam hρ
          {e.val} ε hε
        refine ⟨(Finset.range N).product (Finset.range N), ?_⟩
        filter_upwards [hN] with r hr
        refine (measure_mono ?_).trans hr.le
        intro q hq
        have h : ¬ (q.1.1 e.val < N ∧ q.1.2 e.val < N) := by
          change (q.1.1 e.val, q.1.2 e.val) ∉ (Finset.range N).product (Finset.range N) at hq
          exact fun ⟨h₁, h₂⟩ => hq (Finset.mem_product.mpr ⟨Finset.mem_range.mpr h₁, Finset.mem_range.mpr h₂⟩)
        rcases not_and_or.mp h with h | h
        · exact ⟨e.val, Finset.mem_singleton_self _, false, Nat.le_of_not_gt h⟩
        · exact ⟨e.val, Finset.mem_singleton_self _, true, Nat.le_of_not_gt h⟩
      | inr x => exact mixed_law_block_code_tight he hm hext hfkg hfree hg lam hρ x ε hε
    obtain ⟨K, hK⟩ := uniform_coordinate_tight R _ hf hε hh
    refine ⟨K, fun r => ?_⟩
    have hme : MeasurableSet {z : Sample | z i ∉ K} :=
      measurable_pi_apply i (K.finite_toSet.measurableSet.compl)
    rw [show (P r : Measure Sample) {z | z i ∉ K} =
      (R r : Measure (TangledPair Site)) (encodePair ⁻¹' {z | z i ∉ K}) from
        ProbabilityMeasure.map_apply' (R r) measurable_encodePair.aemeasurable hme]
    exact hK r
  have ha (F : Finset Index) (a : (i : F) → Value i.val) : ∃ p : ℝ≥0,
      Tendsto (fun r => P r (cylinder F {a})) atTop (𝓝 p) := by
    obtain ⟨b, hb, h⟩ := atom_preimage_tendsto he hm hext hfkg hfree hg lam hρ F a
    refine ⟨b.toNNReal, ((ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top hb)).comp h).congr
      fun r => ?_⟩
    exact (ProbabilityMeasure.map_apply (R r) measurable_encodePair.aemeasurable
      ((measurableSet_singleton a).cylinder F)).symm
  obtain ⟨Q, _, hQ⟩ := discrete_cylinder_limit P ht ha
  let ν := Q.map decodePair
  refine ⟨ν, inferInstance, mixed_law_is_probability he hg lam hρ, ?_⟩
  intro E hE hc
  obtain ⟨F, S, hS⟩ := cylinder_decode hc
  have hme : MeasurableSet (cylinder F S) := ((Set.to_countable S).measurableSet).cylinder F
  have hQ' : Tendsto (fun r => (P r : Measure Sample) (cylinder F S)) atTop
      (𝓝 ((Q : Measure Sample) (cylinder F S))) := by
    simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      ENNReal.tendsto_coe.mpr (hQ F S)
  have heq : ∀ᶠ r in atTop, (P r : Measure Sample) (cylinder F S) = mixedLaw g lam ρ r E := by
    filter_upwards [law_decode_encode_eventual (g := g) (lam := lam) (ρ := ρ) hE hc] with r hr
    rw [show (P r : Measure Sample) (cylinder F S) =
      (R r : Measure (TangledPair Site)) (encodePair ⁻¹' cylinder F S) from
        ProbabilityMeasure.map_apply' (R r) measurable_encodePair.aemeasurable hme,
      ← hS, Set.preimage_preimage]
    exact hr
  have hν : (ν : Measure (TangledPair Site)) E = (Q : Measure Sample) (cylinder F S) := by
    rw [show (ν : Measure (TangledPair Site)) E =
      (Q : Measure Sample) (decodePair ⁻¹' E) from
        ProbabilityMeasure.map_apply' Q measurable_decodePair.aemeasurable hE, hS]
  rw [hν]
  exact hQ'.congr' heq

end Phi44.Proofs.GPPSLimit
