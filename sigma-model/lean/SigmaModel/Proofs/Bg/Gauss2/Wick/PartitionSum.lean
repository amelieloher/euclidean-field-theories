module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Pairings
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Partition sums with weights on blocks

Splitting the blocks into two classes gives the cancellation identities used in
WickConnected (L2050 and L3693) and WickOrdered (L2542–L2548).
-/

public section

open Classical Finset

namespace SigmaModel.Bg.WickPairings

noncomputable section

variable {ι : Type*} [DecidableEq ι]

private theorem disjoint_parts {s t : Finset ι} (h : Disjoint s t)
    (P : Finpartition s) (Q : Finpartition t) : Disjoint P.parts Q.parts := by
  rw [disjoint_left]
  intro b hb hb'
  exact P.ne_empty hb (disjoint_self.mp (h.mono (P.subset hb) (Q.subset hb')))

private def merge {s t : Finset ι} (ht : t ⊆ s)
    (P : Finpartition t) (Q : Finpartition (s \ t)) : Finpartition s where
  parts := P.parts ∪ Q.parts
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    intro b hb c hc hbc
    rcases mem_union.mp hb with hb | hb <;> rcases mem_union.mp hc with hc | hc
    · exact P.disjoint hb hc hbc
    · exact disjoint_sdiff.mono (P.subset hb) (Q.subset hc)
    · exact disjoint_sdiff.symm.mono (Q.subset hb) (P.subset hc)
    · exact Q.disjoint hb hc hbc
  sup_parts := by rw [sup_union, P.sup_parts, Q.sup_parts, sup_comm, sup_eq_union,
                     sdiff_union_of_subset ht]
  bot_notMem := by simpa only [mem_union, not_or] using
    ⟨P.bot_notMem, Q.bot_notMem⟩

private theorem cut_subset {s : Finset ι} (P : Finpartition s)
    {B : Finset (Finset ι)} (hB : B ⊆ P.parts) : B.sup id ⊆ s :=
  (Finset.sup_le fun _ hb => P.le (hB hb))

private theorem sup_complement {s : Finset ι} (P : Finpartition s)
    {B : Finset (Finset ι)} (hB : B ⊆ P.parts) : (P.parts \ B).sup id = s \ B.sup id := by
  ext i
  simp only [mem_sup, mem_sdiff, id_eq]
  constructor
  · rintro ⟨b, ⟨hb, hbB⟩, hi⟩
    refine ⟨P.subset hb hi, ?_⟩
    rintro ⟨c, hc, hic⟩
    exact hbB (P.eq_of_mem_parts hb (hB hc) hi hic ▸ hc)
  · rintro ⟨hi, hiB⟩
    obtain ⟨b, hb, hib⟩ := P.exists_mem hi
    exact ⟨b, ⟨hb, fun hbB => hiB ⟨b, hbB, hib⟩⟩, hib⟩

private def split {s : Finset ι} (P : Finpartition s)
    {B : Finset (Finset ι)} (hB : B ⊆ P.parts) :
    Σ t : Finset ι, Finpartition t × Finpartition (s \ t) :=
  ⟨B.sup id, P.ofSubset hB rfl, P.ofSubset sdiff_subset (sup_complement P hB)⟩

private theorem split_eq {s : Finset ι}
    (p q : Σ t : Finset ι, Finpartition t × Finpartition (s \ t))
    (h₁ : p.2.1.parts = q.2.1.parts) (h₂ : p.2.2.parts = q.2.2.parts) : p = q := by
  obtain ⟨t, P, Q⟩ := p
  obtain ⟨t', P', Q'⟩ := q
  change P.parts = P'.parts at h₁
  change Q.parts = Q'.parts at h₂
  have ht : t = t' := P.sup_parts.symm.trans ((congrArg (fun b => b.sup id) h₁).trans P'.sup_parts)
  subst t'
  rw [Finpartition.ext h₁, Finpartition.ext h₂]

variable {R : Type*} [CommSemiring R]

/-- Sum over all partitions, with zero weights excluding disallowed blocks. -/
@[expose] def partitionSum (w : Finset ι → R) (s : Finset ι) : R :=
  ∑ P : Finpartition s, ∏ b ∈ P.parts, w b

@[simp]
theorem partitionSum_empty (w : Finset ι → R) : partitionSum w ∅ = 1 := by
  let : Unique (Finpartition (∅ : Finset ι)) :=
    inferInstanceAs (Unique (Finpartition (⊥ : Finset ι)))
  have hp (P : Finpartition (∅ : Finset ι)) : P.parts = ∅ :=
    Finpartition.parts_eq_empty_iff.mpr rfl
  simp [partitionSum, hp]

theorem partitionSum_add (u v : Finset ι → R) (s : Finset ι) :
    partitionSum (fun b => u b + v b) s =
      ∑ t ∈ s.powerset, partitionSum u t * partitionSum v (s \ t) := by
  simp only [partitionSum, prod_add, sum_mul, mul_sum]
  let A := s.powerset.sigma fun t =>
    (univ : Finset (Finpartition t)) ×ˢ (univ : Finset (Finpartition (s \ t)))
  let B := (univ : Finset (Finpartition s)).sigma fun P => P.parts.powerset
  let forward (p : Σ t : Finset ι, Finpartition t × Finpartition (s \ t)) (hp : p ∈ A) :
      Σ P : Finpartition s, Finset (Finset ι) :=
    ⟨merge (mem_powerset.mp (mem_sigma.mp hp).1) p.2.1 p.2.2, p.2.1.parts⟩
  let backward (p : Σ P : Finpartition s, Finset (Finset ι)) (hp : p ∈ B) :=
    split p.1 (mem_powerset.mp (mem_sigma.mp hp).2)
  suffices he :
      (∑ x ∈ A, (∏ b ∈ x.2.1.parts, u b) * ∏ b ∈ x.2.2.parts, v b) =
        ∑ x ∈ B, (∏ b ∈ x.2, u b) * ∏ b ∈ x.1.parts \ x.2, v b by
    simpa only [A, B, sum_sigma, sum_product_right] using he.symm
  refine sum_bij' forward backward ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_sigma.mpr ⟨mem_univ _, mem_powerset.mpr subset_union_left⟩
  · intro p hp
    exact mem_sigma.mpr ⟨mem_powerset.mpr
      (cut_subset p.1 (mem_powerset.mp (mem_sigma.mp hp).2)), by simp⟩
  · rintro ⟨t, P, Q⟩ hp
    have hd := disjoint_parts disjoint_sdiff P Q
    have hdiff : (P.parts ∪ Q.parts) \ P.parts = Q.parts := by
      rw [union_sdiff_cancel_left hd]
    exact split_eq _ _ rfl hdiff
  · rintro ⟨P, U⟩ hp
    apply Sigma.ext
    · apply Finpartition.ext
      exact union_sdiff_of_subset (mem_powerset.mp (mem_sigma.mp hp).2)
    · rfl
  · rintro ⟨t, P, Q⟩ hp
    dsimp only [forward, merge]
    rw [union_sdiff_cancel_left (disjoint_parts disjoint_sdiff P Q)]

theorem partitionSum_congr (s : Finset ι) {u v : Finset ι → R}
    (h : ∀ b ⊆ s, b.Nonempty → u b = v b) :
    partitionSum u s = partitionSum v s := by
  unfold partitionSum
  exact sum_congr rfl fun P _ =>
    prod_congr rfl fun b hb => h b (P.subset hb) (P.nonempty_of_mem_parts hb)

theorem partitionSum_filter (w : Finset ι → R) (ok : Finset ι → Prop)
    [DecidablePred ok] (s : Finset ι) :
    partitionSum (fun b => if ok b then w b else 0) s =
      ∑ P ∈ (univ : Finset (Finpartition s)).filter (fun P => ∀ b ∈ P.parts, ok b),
        ∏ b ∈ P.parts, w b := by
  rw [partitionSum, sum_filter]
  refine sum_congr rfl fun P _ => ?_
  by_cases h : ∀ b ∈ P.parts, ok b
  · rw [ite_eq_left h]
    exact prod_congr rfl fun b hb => ite_eq_left (h b hb)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨b, hb, hbad⟩ := h
    exact prod_eq_zero hb (ite_eq_right hbad)

theorem partitionSum_pairs (w : Finset ι → R) (s : Finset ι) :
    partitionSum (fun b => if b.card = 2 then w b else 0) s = sumWeights w s :=
  by
    rw [partitionSum_filter, sumWeights]
    congr 1
    ext P
    simp only [mem_filter, mem_univ, true_and, IsPairing]

theorem partitionSum_singletons (w : ι → R) (s : Finset ι) :
    partitionSum (fun b => if b.card = 1 then ∏ i ∈ b, w i else 0) s =
      ∏ i ∈ s, w i := by
  rw [partitionSum_filter]
  have he : (univ : Finset (Finpartition s)).filter (fun P => ∀ b ∈ P.parts, b.card = 1) =
      {⊥} := by
    ext P
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      apply (bot_le : ⊥ ≤ P).antisymm'
      intro b hb
      obtain ⟨i, rfl⟩ := card_eq_one.mp (h b hb)
      exact ⟨{i}, by
        rw [Finpartition.parts_bot]
        exact mem_map.mpr ⟨i, P.subset hb (mem_singleton_self _), rfl⟩, le_rfl⟩
    · rintro rfl b hb
      rw [Finpartition.parts_bot] at hb
      obtain ⟨i, _, rfl⟩ := mem_map.mp hb
      exact card_singleton i
  rw [he, sum_singleton, Finpartition.parts_bot, prod_map]
  simp

private theorem partitionSum_restrict_zero (w : Finset ι → R) {s t : Finset ι}
    (h : ¬ s ⊆ t) : partitionSum (fun b => if b ⊆ t then w b else 0) s = 0 := by
  rw [partitionSum_filter]
  exact sum_eq_zero fun P hP => (h fun i hi => by
    obtain ⟨b, hb, hib⟩ := P.exists_mem hi
    exact (mem_filter.mp hP).2 b hb hib).elim

theorem partitionSum_split (u v : Finset ι → R) {s t : Finset ι} (ht : t ⊆ s) :
    partitionSum (fun b => (if b ⊆ t then u b else 0) +
        (if b ⊆ s \ t then v b else 0)) s =
      partitionSum u t * partitionSum v (s \ t) := by
  rw [partitionSum_add]
  rw [sum_eq_single t]
  · congr 1 <;> apply partitionSum_congr <;> intro b hb _ <;> exact ite_eq_left hb
  · intro a ha hne
    by_cases h : a ⊆ t
    · rw [partitionSum_restrict_zero _ (s := s \ a) (t := s \ t), mul_zero]
      intro hsub
      apply hne (h.antisymm fun i hi => of_not_not fun hia =>
        (mem_sdiff.mp (hsub (mem_sdiff.mpr ⟨ht hi, hia⟩))).2 hi)
    · rw [partitionSum_restrict_zero _ h, zero_mul]
  · exact fun h => (h (mem_powerset.mpr ht)).elim

end

end SigmaModel.Bg.WickPairings
