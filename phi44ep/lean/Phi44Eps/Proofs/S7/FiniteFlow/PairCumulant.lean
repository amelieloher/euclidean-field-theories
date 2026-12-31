module

public import Phi44Eps.Statements.Foundations.FndA.Cumulants
import Phi44Eps.Proofs.Foundations.CumulantDerivative.LeonovShiryaev
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex

/-!
# Cumulants with a product of two variables as an entry

Paper `paper/phi44eps.tex`, line 1726: in finite volume `∂_a ∂_b log Z + ∂_a log Z ∂_b log Z` is the mean of `φ(a)φ(b)`, and its derivatives in the source are the cumulants
with the entry `φ(a)φ(b)`. In terms of cumulants,

`cum(F_I, AB) = cum(F_I, A, B) + ∑_{S ⊂ I} cum(F_S, A) cum(F_{I∖S}, B)`.

This is the formula of Leonov and Shiryaev for the groups `{A, B}` and single variables: a partition connects these groups if and only if each of its blocks contains `A` or `B`.
-/

open Finset MeasureTheory

namespace Phi44Eps.Proofs.FiniteFlow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The groups: `A` (the index `some none`) and `B` (the index `none`) are in the group `none`, and every other index is alone. -/
private def pairGroup (o : Option (Option ι)) : Option ι := o.elim none id

/-- An index of the family `F`, as an index of the family with `A` and `B` added. -/
private def old : ι ↪ Option (Option ι) := Function.Embedding.some.trans Function.Embedding.some

omit [Fintype ι] [DecidableEq ι] in
private theorem old_apply (i : ι) : old i = some (some i) := rfl

/-- The block of `A` and `F_S`. -/
private def leftBlock (S : Finset ι) : Finset (Option (Option ι)) := insert (some none) (S.map old)

/-- The block of `B` and the variables that are not in `F_S`. -/
private def rightBlock (S : Finset ι) : Finset (Option (Option ι)) := insert none (Sᶜ.map old)

omit [Fintype ι] in
private theorem mem_leftBlock (S : Finset ι) (o : Option (Option ι)) : o ∈ leftBlock S ↔ o = some none ∨ ∃ i ∈ S, some (some i) = o := by
  simp [leftBlock, old_apply]

private theorem mem_rightBlock (S : Finset ι) (o : Option (Option ι)) : o ∈ rightBlock S ↔ o = none ∨ ∃ i, i ∉ S ∧ some (some i) = o := by
  simp [rightBlock, old_apply]

private theorem leftBlock_ne_rightBlock (S : Finset ι) : leftBlock S ≠ rightBlock S := fun h => by
  have h1 : none ∈ leftBlock S := h ▸ (mem_rightBlock S _).mpr (Or.inl rfl)
  simp [mem_leftBlock] at h1

/-- The partition into the two blocks. -/
private def pairPartition (S : Finset ι) : Finpartition (univ : Finset (Option (Option ι))) :=
  Finpartition.ofExistsUnique {leftBlock S, rightBlock S} (fun _ _ => subset_univ _)
    (fun o _ => by
      rcases o with _ | _ | i
      · exact ⟨rightBlock S, by simp [mem_rightBlock], fun Q hQ => by
          rcases mem_insert.mp hQ.1 with rfl | h
          · simp [mem_leftBlock] at hQ
          · exact mem_singleton.mp h⟩
      · exact ⟨leftBlock S, by simp [mem_leftBlock], fun Q hQ => by
          rcases mem_insert.mp hQ.1 with rfl | h
          · rfl
          · rw [mem_singleton.mp h] at hQ
            simp [mem_rightBlock] at hQ⟩
      · by_cases hi : i ∈ S
        · exact ⟨leftBlock S, by simp [mem_leftBlock, hi], fun Q hQ => by
            rcases mem_insert.mp hQ.1 with rfl | h
            · rfl
            · rw [mem_singleton.mp h] at hQ
              simp [mem_rightBlock, hi] at hQ⟩
        · exact ⟨rightBlock S, by simp [mem_rightBlock, hi], fun Q hQ => by
            rcases mem_insert.mp hQ.1 with rfl | h
            · simp [mem_leftBlock, hi] at hQ
            · exact mem_singleton.mp h⟩)
    (by simp [leftBlock, rightBlock, eq_comm (a := (∅ : Finset (Option (Option ι))))])

private theorem pairPartition_parts (S : Finset ι) : (pairPartition S).parts = {leftBlock S, rightBlock S} := rfl

private theorem pairPartition_injective : Function.Injective (pairPartition : Finset ι → _) := fun S T h => by
  have h1 : leftBlock S ∈ (pairPartition T).parts := by rw [← h, pairPartition_parts]; exact mem_insert_self _ _
  rw [pairPartition_parts, mem_insert, mem_singleton] at h1
  rcases h1 with h1 | h1
  · ext i
    simpa [mem_leftBlock] using congrArg (some (some i) ∈ ·) h1
  · have h2 : some none ∈ rightBlock T := h1 ▸ (mem_leftBlock S _).mpr (Or.inl rfl)
    simp [mem_rightBlock] at h2

/-- A partition connects the groups if and only if every block contains `A` or `B`. -/
private theorem connectsGroups_iff (π : Finpartition (univ : Finset (Option (Option ι)))) :
    ConnectsGroups pairGroup π ↔ ∀ Q ∈ π.parts, none ∈ Q ∨ some none ∈ Q := by
  constructor
  · intro h Q hQ
    by_contra hn
    rw [not_or] at hn
    have hform : ∀ o ∈ Q, ∃ i, o = some (some i) := fun o ho => by
      rcases o with _ | _ | i
      · exact absurd ho hn.1
      · exact absurd ho hn.2
      · exact ⟨i, rfl⟩
    have hS := h (Q.image pairGroup) ((π.nonempty_of_mem_parts hQ).image _) fun Q' hQ' => by
      by_cases he : Q' = Q
      · exact Or.inl (he ▸ subset_refl _)
      · refine Or.inr (disjoint_left.mpr fun c hc hc' => he ?_)
        obtain ⟨o', ho', rfl⟩ := mem_image.mp hc
        obtain ⟨o, ho, hoo⟩ := mem_image.mp hc'
        obtain ⟨i, rfl⟩ := hform o ho
        have : o' = some (some i) := by
          rcases o' with _ | _ | j
          · simp [pairGroup] at hoo
          · simp [pairGroup] at hoo
          · simpa [pairGroup] using hoo.symm
        exact π.eq_of_mem_parts hQ' hQ ho' (this ▸ ho)
    have h0 : none ∈ Q.image pairGroup := hS ▸ mem_univ _
    obtain ⟨o, ho, hoo⟩ := mem_image.mp h0
    obtain ⟨i, rfl⟩ := hform o ho
    simp [pairGroup] at hoo
  · intro h S hS hc
    have h0 : ∀ Q ∈ π.parts, none ∈ Q.image pairGroup := fun Q hQ => by
      rcases h Q hQ with h | h
      · exact mem_image.mpr ⟨_, h, rfl⟩
      · exact mem_image.mpr ⟨_, h, rfl⟩
    have hcover : ∀ c : Option ι, ∃ Q ∈ π.parts, c ∈ Q.image pairGroup := fun c => by
      obtain ⟨Q, hQ, hm⟩ := π.exists_mem (mem_univ (some c))
      exact ⟨Q, hQ, mem_image.mpr ⟨_, hm, by simp [pairGroup]⟩⟩
    have hnone : none ∈ S := by
      obtain ⟨c, hcS⟩ := hS
      obtain ⟨Q, hQ, hm⟩ := hcover c
      rcases hc Q hQ with h1 | h1
      · exact h1 (h0 Q hQ)
      · exact absurd hcS (disjoint_left.mp h1 hm)
    refine eq_univ_of_forall fun c => ?_
    obtain ⟨Q, hQ, hm⟩ := hcover c
    rcases hc Q hQ with h1 | h1
    · exact h1 hm
    · exact absurd hnone (disjoint_left.mp h1 (h0 Q hQ))

/-- The partition into one block. -/
private def oneBlock : Finpartition (univ : Finset (Option (Option ι))) := Finpartition.indiscrete (univ_nonempty.ne_empty)

private theorem oneBlock_parts : (oneBlock (ι := ι)).parts = {univ} := rfl

/-- The partitions that connect the groups. -/
private theorem filter_connects [DecidablePred fun π : Finpartition (univ : Finset (Option (Option ι))) => ConnectsGroups pairGroup π] :
    univ.filter (fun π : Finpartition (univ : Finset (Option (Option ι))) => ConnectsGroups pairGroup π) =
      insert oneBlock (univ.image pairPartition) := by
  ext π
  rw [mem_filter, connectsGroups_iff, mem_insert, mem_image]
  constructor
  · rintro ⟨-, h⟩
    have hB := π.part_mem.mpr (mem_univ none)
    have hA := π.part_mem.mpr (mem_univ (some none))
    have hBm := π.mem_part_self.mpr (mem_univ none)
    have hAm := π.mem_part_self.mpr (mem_univ (some none))
    have hparts : ∀ Q, Q ∈ π.parts ↔ Q = π.part (some none) ∨ Q = π.part none := fun Q => by
      constructor
      · intro hQ
        rcases h Q hQ with h | h
        · exact Or.inr (π.part_eq_of_mem hQ h).symm
        · exact Or.inl (π.part_eq_of_mem hQ h).symm
      · rintro (rfl | rfl)
        · exact hA
        · exact hB
    have hcover : ∀ o, o ∈ π.part (some none) ∨ o ∈ π.part none := fun o => by
      obtain ⟨Q, hQ, hm⟩ := π.exists_mem (mem_univ o)
      rcases (hparts Q).mp hQ with rfl | rfl
      · exact Or.inl hm
      · exact Or.inr hm
    by_cases he : π.part (some none) = π.part none
    · left
      apply Finpartition.ext
      have hu : π.part none = univ := eq_univ_of_forall fun o => (hcover o).elim (fun h => he ▸ h) id
      ext Q
      rw [hparts, he, or_self, hu, oneBlock_parts, mem_singleton]
    · right
      have hdisj : ∀ o, o ∈ π.part (some none) → o ∉ π.part none := fun o h1 h2 => he (π.eq_of_mem_parts hA hB h1 h2)
      let S : Finset ι := univ.filter fun i => some (some i) ∈ π.part (some none)
      have hL : leftBlock S = π.part (some none) := by
        ext o
        rw [mem_leftBlock]
        rcases o with _ | _ | i
        · simpa using fun h => hdisj _ h hBm
        · simp [hAm]
        · simp [S]
      have hR : rightBlock S = π.part none := by
        ext o
        rw [mem_rightBlock]
        rcases o with _ | _ | i
        · simp [hBm]
        · simpa using hdisj _ hAm
        · have h1 := hcover (some (some i))
          have h2 := hdisj (some (some i))
          simp only [S, mem_filter, mem_univ, true_and, reduceCtorEq, false_or, Option.some.injEq, exists_eq_right]
          tauto
      refine ⟨S, mem_univ _, Finpartition.ext ?_⟩
      ext Q
      rw [pairPartition_parts, mem_insert, mem_singleton, hL, hR, hparts]
  · rintro (rfl | ⟨S, -, rfl⟩)
    · refine ⟨mem_univ _, fun Q hQ => ?_⟩
      rw [oneBlock_parts, mem_singleton] at hQ
      exact Or.inl (hQ ▸ mem_univ _)
    · refine ⟨mem_univ _, fun Q hQ => ?_⟩
      rw [pairPartition_parts, mem_insert, mem_singleton] at hQ
      rcases hQ with rfl | rfl
      · exact Or.inr ((mem_leftBlock S _).mpr (Or.inl rfl))
      · exact Or.inl ((mem_rightBlock S _).mpr (Or.inl rfl))

private theorem oneBlock_notMem : oneBlock ∉ univ.image (pairPartition (ι := ι)) := fun h => by
  obtain ⟨S, -, hS⟩ := mem_image.mp h
  have h1 := congrArg (fun π => #π.parts) hS
  simp only [pairPartition_parts, oneBlock_parts, card_singleton, card_pair (leftBlock_ne_rightBlock S)] at h1
  omega

/-- The cumulant of a block, indexed by another type. -/
private theorem jointCumulant_block {Ω κ I : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] [DecidableEq I] (μ : Measure Ω)
    (f : κ ↪ I) {Q : Finset I} [DecidableEq Q] (hQ : univ.map f = Q) (G : I → Ω → ℝ) :
    jointCumulant μ (fun i : Q => G i) = jointCumulant μ fun k => G (f k) := by
  have hm : ∀ k, f k ∈ Q := fun k => hQ ▸ mem_map_of_mem f (mem_univ k)
  let e : κ ≃ Q := Equiv.ofBijective (fun k => ⟨f k, hm k⟩) ⟨fun k l h => f.injective (congrArg Subtype.val h), fun ⟨i, hi⟩ => by
    rw [← hQ, mem_map] at hi
    obtain ⟨k, -, rfl⟩ := hi
    exact ⟨k, rfl⟩⟩
  exact (LogLaplace.jointCumulant_equiv μ e fun i : Q => G i).symm

/-- The indices of `F_S` and one more index `a`, among all indices. -/
private def blockEmbedding (S : Finset ι) (a : Option (Option ι)) (ha : ∀ i : ι, a ≠ some (some i)) : Option S ↪ Option (Option ι) where
  toFun o := o.elim a fun i => some (some i.1)
  inj' := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h (ha _)
    · exact absurd h.symm (ha _)
    · exact congrArg some (Subtype.ext (Option.some.inj (Option.some.inj h)))

omit [Fintype ι] in
private theorem map_blockEmbedding (S : Finset ι) (a : Option (Option ι)) (ha : ∀ i : ι, a ≠ some (some i)) :
    univ.map (blockEmbedding S a ha) = insert a (S.map old) := by
  ext o
  rw [mem_map, mem_insert, mem_map]
  constructor
  · rintro ⟨_ | i, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i.1, i.2, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨none, mem_univ _, rfl⟩
    · exact ⟨some ⟨i, hi⟩, mem_univ _, rfl⟩

/-- **A cumulant with a product as an entry**: `cum(F_I, AB) = cum(F_I, A, B) + ∑_{S ⊂ I} cum(F_S, A) cum(F_{I∖S}, B)`. The index of `B` is `none`, that of `A` is `some none`. -/
public theorem jointCumulant_mul {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι]
    (F : ι → Ω → ℝ) (A B : Ω → ℝ) (h : HasJointMoments μ fun o : Option (Option ι) => o.elim B fun o' => o'.elim A F) :
    jointCumulant μ (fun o : Option ι => o.elim (fun ω => A ω * B ω) F) =
      jointCumulant μ (fun o : Option (Option ι) => o.elim B fun o' => o'.elim A F) +
        ∑ S : Finset ι, jointCumulant μ (fun o : Option S => o.elim A fun i => F i) *
          jointCumulant μ (fun o : Option (Sᶜ : Finset ι) => o.elim B fun i => F i) := by
  classical
  set G : Option (Option ι) → Ω → ℝ := fun o => o.elim B fun o' => o'.elim A F with hG
  have key := leonovShiryaev Ω μ (Option (Option ι)) (Option ι) pairGroup G h
  have hgroup : (fun (j : Option ι) ω => ∏ i with pairGroup i = j, G i ω) = fun o : Option ι => o.elim (fun ω => A ω * B ω) F := by
    funext j ω
    rcases j with _ | j
    · have : univ.filter (fun i : Option (Option ι) => pairGroup i = none) = {some none, none} := by
        ext o
        rw [mem_filter]
        rcases o with _ | _ | i <;> simp [pairGroup]
      rw [this, prod_pair (by simp)]
      rfl
    · have : univ.filter (fun i : Option (Option ι) => pairGroup i = some j) = {some (some j)} := by
        ext o
        rw [mem_filter]
        rcases o with _ | _ | i <;> simp [pairGroup]
      rw [this, prod_singleton]
      rfl
  rw [hgroup] at key
  rw [key, filter_connects, sum_insert oneBlock_notMem, sum_image fun _ _ _ _ h => pairPartition_injective h]
  congr 1
  · rw [oneBlock_parts, prod_singleton]
    exact jointCumulant_block μ (Function.Embedding.refl _) (by simp) G
  · refine sum_congr rfl fun S _ => ?_
    rw [pairPartition_parts, prod_pair (leftBlock_ne_rightBlock S)]
    refine congrArg₂ (· * ·) ((jointCumulant_block μ (blockEmbedding S (some none) (by simp)) (map_blockEmbedding _ _ _) G).trans ?_)
      ((jointCumulant_block μ (blockEmbedding Sᶜ none (by simp)) (map_blockEmbedding _ _ _) G).trans ?_)
    · congr 1
      funext o
      rcases o with _ | i <;> rfl
    · congr 1
      funext o
      rcases o with _ | i <;> rfl

end Phi44Eps.Proofs.FiniteFlow
