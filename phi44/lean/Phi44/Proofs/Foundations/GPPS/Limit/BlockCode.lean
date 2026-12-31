module

public import Phi44.Proofs.Foundations.GPPS.Limit.Incident
public import Phi44.Proofs.Foundations.GPPS.Limit.PortLists
public import Phi44.Proofs.Foundations.GPPS.Limit.Truncation
import Mathlib.Data.Finset.Powerset

/-! # Countable coordinates for finite labelled block matrices -/

open Filter MeasureTheory Set
open scoped ENNReal Classical

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

public abbrev PortPair := ColouredPort Site × ColouredPort Site
public abbrev BlockCode := Finset PortPair

/-- The Boolean matrix represented by its finite set of true entries. -/
@[expose] public noncomputable def decodeBlock (s : BlockCode) : BlockMatrix :=
  fun p q => decide ((p, q) ∈ s)

@[expose] public def trueEntries (M : BlockMatrix) : Set PortPair :=
  {z | M z.1 z.2 = true}

/-- Encode the true entries of a finite matrix. The infinite case is only
used to extend the encoding to the ambient raw product space. -/
@[expose] public noncomputable def encodeBlock (M : BlockMatrix) : BlockCode :=
  if h : (trueEntries M).Finite then h.toFinset else ∅

private theorem trueEntries_decode (s : BlockCode) :
    trueEntries (decodeBlock s) = (↑s : Set PortPair) := by
  ext z
  simp [trueEntries, decodeBlock]

private theorem decode_encodeBlock {M : BlockMatrix} (h : (trueEntries M).Finite) :
    decodeBlock (encodeBlock M) = M := by
  rw [encodeBlock, dite_eq_left h]
  funext p q
  apply Bool.eq_iff_iff.mpr
  simp [decodeBlock, trueEntries]

private theorem encode_decodeBlock (s : BlockCode) : encodeBlock (decodeBlock s) = s := by
  have h : (trueEntries (decodeBlock s)).Finite := trueEntries_decode s ▸ s.finite_toSet
  rw [encodeBlock, dite_eq_left h]
  ext z
  rw [Set.Finite.mem_toFinset, trueEntries_decode]
  rfl

public theorem measurable_encodeBlock : Measurable encodeBlock := by
  apply measurable_to_countable'
  intro s
  have he : encodeBlock ⁻¹' {s} = {decodeBlock s} ∪
      (if s = ∅ then (⋃ t : BlockCode, {decodeBlock t})ᶜ else ∅) := by
    ext M
    by_cases h : (trueEntries M).Finite
    · have hM := decode_encodeBlock h
      constructor
      · intro hm
        have hMs : encodeBlock M = s := hm
        exact Or.inl (hMs ▸ hM.symm)
      · rintro (h₁ | h₂)
        · have hm : M = decodeBlock s := h₁
          exact encode_decodeBlock s ▸ congrArg encodeBlock hm
        · by_cases hs : s = ∅
          · rw [ite_eq_left hs] at h₂
            exact (h₂ (Set.mem_iUnion.mpr ⟨encodeBlock M, hM.symm⟩)).elim
          · rw [ite_eq_right hs] at h₂
            exact h₂.elim
    · have hn : M ∉ ⋃ t : BlockCode, {decodeBlock t} := by
        intro hm
        obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hm
        have he : M = decodeBlock t := ht
        rw [he, trueEntries_decode] at h
        exact h t.finite_toSet
      have hM : encodeBlock M = ∅ := dite_eq_right h
      by_cases hs : s = ∅
      · rw [hs, ite_eq_left rfl]
        exact iff_of_true hM (Or.inr hn)
      · rw [ite_eq_right hs]
        refine iff_of_false (fun h' => hs ((show encodeBlock M = s from h').symm.trans hM)) ?_
        rintro (hm | hm)
        · exact hn (Set.mem_iUnion.mpr ⟨s, hm⟩)
        · exact hm.elim
  rw [he]
  refine (measurableSet_singleton _).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion fun _ => measurableSet_singleton _).compl
  · exact MeasurableSet.empty

public theorem labelTanglings_encode_decode {U : Finset Site} {n m : Current (Option Site)}
    (τ : LocalTanglings U n m 0 0) (x : Site) :
    decodeBlock (encodeBlock ((labelTanglings U n m 0 0 τ).2 x)) =
      (labelTanglings U n m 0 0 τ).2 x := by
  apply decode_encodeBlock
  let L := ((portList U n 0 x).toFinset.image fun p => (false, p)) ∪
    ((portList U m 0 x).toFinset.image fun p => (true, p))
  apply ((L.product L).finite_toSet).subset
  have hm (p : ColouredPort Site) (h : p.2 ∈ portList U (if p.1 then m else n) 0 x) : p ∈ L := by
    obtain ⟨c, p⟩ := p
    cases c
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr h))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr h))
  rintro ⟨p, q⟩ hpq
  obtain ⟨hp, hq⟩ := labelTanglings_present hpq
  exact Finset.mem_product.mpr ⟨hm p hp, hm q hq⟩

private noncomputable def boundedPorts (x : Site) (N : ℕ) : Finset (ColouredPort Site) :=
  ((Finset.univ : Finset Bool).product ((latticeNeighbours x).product (Finset.range N))).image
    fun (c, y, i) => (c, .inl (some y, i))

private theorem bounded_port_member {g lam : ℝ} {U : Finset Site} {η : Field}
    {x : Site} (hU : latticeNeighbours x ⊆ U) {c : Bool} {n m : Current (Option Site)}
    (hn : currentWeight g lam U true (latticeCoupling U η) 0 n ≠ 0)
    (hm : currentWeight g lam U false (latticeCoupling U η) 0 m ≠ 0)
    {N : ℕ} (hN : ∀ e ∈ latticeIncident x, n e < N ∧ m e < N) {p : Port Site}
    (hp : p ∈ portList U (if c then m else n) 0 x) : (c, p) ∈ boundedPorts x N := by
  obtain ⟨y, i, rfl, _, _, hi⟩ := (mem_sourceless_portList _ _ _ _).mp hp
  have hy : s(some x, y) ∈ latticeIncident x := by
    by_contra he
    cases c
    · exact (Nat.not_lt_zero i) (incident_current_zero hU hn y he ▸ hi)
    · exact (Nat.not_lt_zero i) (incident_current_zero hU hm y he ▸ hi)
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hy
  have hyz : y = some z := by
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.2.symm
    · exact (h.2.trans h.1).symm
  subst y
  have hiN : i < N := by
    cases c
    · exact hi.trans ((hN _ hy).1)
    · exact hi.trans ((hN _ hy).2)
  unfold boundedPorts
  exact Finset.mem_image.mpr ⟨(c, z, i),
    Finset.mem_product.mpr ⟨Finset.mem_univ c, Finset.mem_product.mpr ⟨hz, Finset.mem_range.mpr hiN⟩⟩,
    rfl⟩

private theorem law_mono_on_atoms {g lam : ℝ} {ρ : TanglingFamily} (r : ℕ)
    {E D : Set (TangledPair Site)} (hE : MeasurableSet E) (hD : MeasurableSet D)
    (h : ∀ (n m : Current (Option Site)),
      currentWeight g lam (box r) true (latticeCoupling (box r) (plusBoundary r)) 0 n ≠ 0 →
      currentWeight g lam (box r) false (latticeCoupling (box r) (plusBoundary r)) 0 m ≠ 0 →
      ∀ τ : LocalTanglings (box r) n m 0 0,
        labelTanglings (box r) n m 0 0 τ ∈ E → labelTanglings (box r) n m 0 0 τ ∈ D) :
    mixedLaw g lam ρ r E ≤ mixedLaw g lam ρ r D := by
  rw [mixed_law_apply_atoms r hE, mixed_law_apply_atoms r hD]
  apply mul_le_mul_right _ _
  apply ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun m =>
    ENNReal.tsum_le_tsum fun τ => ?_
  by_cases hn : currentWeight g lam (box r) true (latticeCoupling (box r) (plusBoundary r)) 0 n = 0
  · simp [hn]
  by_cases hm : currentWeight g lam (box r) false (latticeCoupling (box r) (plusBoundary r)) 0 m = 0
  · simp [hm]
  by_cases hq : labelTanglings (box r) n m 0 0 τ ∈ E
  · rw [ite_eq_left hq, ite_eq_left (h n m hn hm τ hq)]
  · rw [ite_eq_right hq]
    exact bot_le

private theorem label_code_mem_bound {g lam : ℝ} {U : Finset Site} {η : Field}
    {x : Site} (hU : latticeNeighbours x ⊆ U) {n m : Current (Option Site)}
    (hn : currentWeight g lam U true (latticeCoupling U η) 0 n ≠ 0)
    (hm : currentWeight g lam U false (latticeCoupling U η) 0 m ≠ 0)
    {N : ℕ} (hN : ∀ e ∈ latticeIncident x, n e < N ∧ m e < N)
    (τ : LocalTanglings U n m 0 0) :
    encodeBlock ((labelTanglings U n m 0 0 τ).2 x) ∈
      ((boundedPorts x N).product (boundedPorts x N)).powerset := by
  apply Finset.mem_powerset.mpr
  intro z hz
  have ht : (labelTanglings U n m 0 0 τ).2 x z.1 z.2 = true := by
    have hdecode := congrFun (congrFun (labelTanglings_encode_decode τ x) z.1) z.2
    rw [← hdecode]
    exact decide_eq_true hz
  obtain ⟨hp, hq⟩ := labelTanglings_present ht
  exact Finset.mem_product.mpr ⟨bounded_port_member hU hn hm hN hp,
    bounded_port_member hU hn hm hN hq⟩

private theorem measurable_count_tail (F : Finset (Edge (Option Site))) (N : ℕ) :
    MeasurableSet {q | ∃ e ∈ F, ∃ c : Bool, N ≤ edgeCount q c e} := by
  have hh : {q | ∃ e ∈ F, ∃ c : Bool, N ≤ edgeCount q c e} =
      ⋃ e ∈ F, ⋃ c : Bool, {q | N ≤ edgeCount q c e} := by
    ext q
    simp
  rw [hh]
  exact MeasurableSet.biUnion F.finite_toSet.countable fun e _ =>
    MeasurableSet.iUnion fun c => measurable_edgeCount c e ((Set.to_countable _).measurableSet)

private theorem not_count_tail {F : Finset (Edge (Option Site))} {N : ℕ}
    (q : TangledPair Site) (h : q ∉ {q | ∃ e ∈ F, ∃ c : Bool, N ≤ edgeCount q c e}) :
    ∀ e ∈ F, q.1.1 e < N ∧ q.1.2 e < N := by
  intro e he
  exact ⟨Nat.lt_of_not_ge fun h' => h ⟨e, he, false, h'⟩,
    Nat.lt_of_not_ge fun h' => h ⟨e, he, true, h'⟩⟩

private theorem codeTail_measurable (x : Site) (B : Finset BlockCode) :
    MeasurableSet {q : TangledPair Site | encodeBlock (q.2 x) ∉ B} :=
  (measurable_encodeBlock.comp ((measurable_pi_apply x).comp measurable_snd))
    (B.finite_toSet.measurableSet.compl)

private noncomputable def codeTail (x : Site) (N : ℕ) : Set (TangledPair Site) :=
  {q | encodeBlock (q.2 x) ∉ ((boundedPorts x N).product (boundedPorts x N)).powerset}

private def countTail (x : Site) (N : ℕ) : Set (TangledPair Site) :=
  {q | ∃ e ∈ latticeIncident x, ∃ c : Bool, N ≤ edgeCount q c e}

private theorem codeTail_subset_of_bound (q : TangledPair Site) (x : Site) (N : ℕ)
    (B : Finset BlockCode)
    (h : (∀ e ∈ latticeIncident x, q.1.1 e < N ∧ q.1.2 e < N) →
      encodeBlock (q.2 x) ∈ B) :
    encodeBlock (q.2 x) ∉ B → q ∈ countTail x N := by
  intro hq
  by_cases hq' : q ∈ countTail x N
  · exact hq'
  · have hh := not_count_tail (F := latticeIncident x) (N := N) q hq'
    exact False.elim (hq (h hh))

private theorem label_codeTail_subset_countTail {g lam : ℝ} (r N : ℕ) (x : Site)
    (hr : latticeNeighbours x ⊆ box r) (n m : Current (Option Site))
    (hn : currentWeight g lam (box r) true (latticeCoupling (box r) (plusBoundary r)) 0 n ≠ 0)
    (hm : currentWeight g lam (box r) false (latticeCoupling (box r) (plusBoundary r)) 0 m ≠ 0)
    (τ : LocalTanglings (box r) n m 0 0) :
    labelTanglings (box r) n m 0 0 τ ∈ codeTail x N →
      labelTanglings (box r) n m 0 0 τ ∈ countTail x N := by
  have hh (h : ∀ e ∈ latticeIncident x, n e < N ∧ m e < N) :=
    label_code_mem_bound (g := g) (lam := lam) (η := plusBoundary r) hr hn hm h τ
  exact codeTail_subset_of_bound (labelTanglings (box r) n m 0 0 τ) x N
    ((boundedPorts x N).product (boundedPorts x N)).powerset hh

private theorem law_code_tail_le_count_tail {g lam : ℝ} {ρ : TanglingFamily}
    (r N : ℕ) (x : Site) (hr : latticeNeighbours x ⊆ box r) :
    mixedLaw g lam ρ r (codeTail x N) ≤ mixedLaw g lam ρ r (countTail x N) :=
  law_mono_on_atoms r (codeTail_measurable x _) (measurable_count_tail (latticeIncident x) N)
    (label_codeTail_subset_countTail r N x hr)

/-- Truncating the eight incident edge counts bounds the block code by a
finite set, uniformly once all neighbours are inside the box. -/
public theorem mixed_law_block_code_tight (he : GPPSCurrentExpansion.Stmt)
    (hm : GibbsMoments.Stmt) (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (x : Site) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ B : Finset BlockCode, ∀ᶠ r in atTop,
      mixedLaw g lam ρ r {q | encodeBlock (q.2 x) ∉ B} ≤ ε := by
  classical
  obtain ⟨N, hN⟩ := mixed_law_finite_edge_truncation he hm hext hfkg hfree hg lam hρ
    (latticeIncident x) ε hε
  let B := ((boundedPorts x N).product (boundedPorts x N)).powerset
  have hbox : ∀ᶠ r in atTop, latticeNeighbours x ⊆ box r :=
    (eventually_all_finset _).mpr fun y _ => eventually_mem_box y
  refine ⟨B, ?_⟩
  filter_upwards [hbox, hN] with r hr hNr
  exact (law_code_tail_le_count_tail (g := g) (lam := lam) (ρ := ρ) r N x hr).trans hNr.le

end Phi44.Proofs.GPPSLimit
