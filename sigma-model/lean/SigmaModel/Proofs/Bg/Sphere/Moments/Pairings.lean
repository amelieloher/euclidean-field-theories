module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Moments

/-! # Labelled pairing count in SphereMoments (L7811) -/

public section

open Finset
open Classical

namespace SigmaModel.Bg.SphereMomentProof

noncomputable section

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι]

private def isMatching (a : ι → κ) (σ : Equiv.Perm ι) : Prop :=
  ∀ i, σ (σ i) = i ∧ σ i ≠ i ∧ a (σ i) = a i

private def matchingBlocks (a : ι → κ) (P : Finpartition (univ : Finset ι)) : Prop :=
  ∀ b ∈ P.parts, ∀ i ∈ b, ∀ j ∈ b, a i = a j

omit [Fintype ι] in
private theorem orbit_eq_of_mem {a : ι → κ} {σ : Equiv.Perm ι} (hσ : isMatching a σ)
    {i j : ι} (hi : i ∈ ({j, σ j} : Finset ι)) : ({j, σ j} : Finset ι) = {i, σ i} := by
  rcases mem_insert.mp hi with rfl | h
  · rfl
  · obtain rfl := mem_singleton.mp h
    rw [(hσ j).1, pair_comm]

private def partitionOfMatching (a : ι → κ) (σ : Equiv.Perm ι) (hσ : isMatching a σ) :
    Finpartition (univ : Finset ι) :=
  Finpartition.ofExistsUnique (univ.image fun i => {i, σ i})
    (fun _ _ => subset_univ _) (by
      intro i _
      refine ⟨{i, σ i}, ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, by simp⟩, ?_⟩
      rintro _ ⟨hb, hi⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      exact orbit_eq_of_mem hσ hi) (by
      intro h
      obtain ⟨j, _, hj⟩ := mem_image.mp h
      exact (insert_nonempty j {σ j}).ne_empty hj)

private theorem partitionOfMatching_part (a : ι → κ) (σ : Equiv.Perm ι)
    (hσ : isMatching a σ) (i : ι) : (partitionOfMatching a σ hσ).part i = {i, σ i} := by
  apply Finpartition.part_eq_of_mem
  · exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
  · simp

private theorem partitionOfMatching_spec (a : ι → κ) (σ : Equiv.Perm ι)
    (hσ : isMatching a σ) :
    IsPairing (partitionOfMatching a σ hσ) ∧ matchingBlocks a (partitionOfMatching a σ hσ) := by
  constructor
  · intro b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    exact WickPairings.pair_card (hσ i).2.1.symm
  · intro b hb i hi j hj
    obtain ⟨l, _, rfl⟩ := mem_image.mp hb
    have h (k : ι) (hk : k ∈ ({l, σ l} : Finset ι)) : a k = a l := by
      rcases mem_insert.mp hk with rfl | hk
      · rfl
      · rw [mem_singleton.mp hk, (hσ l).2.2]
    exact (h i hi).trans (h j hj).symm

omit [Fintype ι] in
private theorem orbit_other_unique {i j k : ι} (hj : j ≠ i)
    (h : ({i, j} : Finset ι) = {i, k}) : j = k := by
  have hm : j ∈ ({i, k} : Finset ι) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hj)

private theorem exists_partner (P : Finpartition (univ : Finset ι)) (hP : IsPairing P) (i : ι) :
    ∃ j, j ≠ i ∧ P.part i = {i, j} := by
  obtain ⟨j, k, hjk, hb⟩ := card_eq_two.mp (hP _ (P.part_mem.mpr (mem_univ i)))
  have hi : i = j ∨ i = k := by simpa [hb] using P.mem_part (mem_univ i)
  rcases hi with rfl | rfl
  · exact ⟨k, hjk.symm, hb⟩
  · exact ⟨j, hjk, hb.trans (pair_comm _ _)⟩

private def partner (P : Finpartition (univ : Finset ι)) (hP : IsPairing P) (i : ι) : ι :=
  (exists_partner P hP i).choose

private theorem partner_spec (P : Finpartition (univ : Finset ι)) (hP : IsPairing P) (i : ι) :
    partner P hP i ≠ i ∧ P.part i = {i, partner P hP i} :=
  (exists_partner P hP i).choose_spec

private theorem partner_involutive (P : Finpartition (univ : Finset ι)) (hP : IsPairing P) :
    Function.Involutive (partner P hP) := by
  intro i
  have hj := partner_spec P hP i
  have hk := partner_spec P hP (partner P hP i)
  have he : P.part (partner P hP i) = P.part i := by
    apply P.part_eq_of_mem (P.part_mem.mpr (mem_univ i))
    rw [hj.2]
    simp
  apply orbit_other_unique hk.1
  rw [← hk.2, he, hj.2, pair_comm]

private def matchingOfPartition (P : Finpartition (univ : Finset ι)) (hP : IsPairing P) :
    Equiv.Perm ι :=
  ⟨partner P hP, partner P hP, partner_involutive P hP, partner_involutive P hP⟩

private theorem matchingOfPartition_spec {a : ι → κ} (P : Finpartition (univ : Finset ι))
    (hP : IsPairing P) (ha : matchingBlocks a P) : isMatching a (matchingOfPartition P hP) := by
  intro i
  change partner P hP (partner P hP i) = i ∧ partner P hP i ≠ i ∧
    a (partner P hP i) = a i
  refine ⟨partner_involutive P hP i, (partner_spec P hP i).1, ?_⟩
  apply ha _ (P.part_mem.mpr (mem_univ i))
  · simp [(partner_spec P hP i).2]
  · exact P.mem_part (mem_univ i)

private theorem card_matchings (a : ι → κ) :
    ((univ : Finset (Equiv.Perm ι)).filter (isMatching a)).card =
      (((univ : Finset (Finpartition (univ : Finset ι))).filter IsPairing).filter
        (matchingBlocks a)).card := by
  refine card_bij (fun σ hσ => partitionOfMatching a σ (mem_filter.mp hσ).2) ?_ ?_ ?_
  · intro σ hσ
    have h := partitionOfMatching_spec a σ (mem_filter.mp hσ).2
    simp only [mem_filter, mem_univ, true_and]
    exact h
  · intro σ hσ τ hτ h
    apply Equiv.Perm.ext
    intro i
    have hs := (mem_filter.mp hσ).2 i
    exact orbit_other_unique hs.2.1
      ((partitionOfMatching_part a σ _ i).symm.trans
        (h ▸ partitionOfMatching_part a τ _ i))
  · intro P hP
    have hpair := (mem_filter.mp (mem_filter.mp hP).1).2
    let σ := matchingOfPartition P hpair
    have hσ := matchingOfPartition_spec P hpair (mem_filter.mp hP).2
    refine ⟨σ, mem_filter.mpr ⟨mem_univ _, hσ⟩, ?_⟩
    apply Finpartition.ext
    ext b
    change b ∈ univ.image (fun i => ({i, σ i} : Finset ι)) ↔ b ∈ P.parts
    constructor
    · intro hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      change ({i, partner P hpair i} : Finset ι) ∈ P.parts
      rw [← (partner_spec P hpair i).2]
      exact P.part_mem.mpr (mem_univ _)
    · intro hb
      obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hb
      refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
      exact (partner_spec P hpair i).2.symm.trans (P.part_eq_of_mem hb hi)

variable [DecidableEq κ]

/-- With identity covariance, each Wick block contributes precisely the equality test on its
two labels. The surviving partitions are counted by fixed-point-free involutions. -/
theorem sumWeights_one_eq_card (a : ι → κ) :
    WickPairings.sumWeights (WickPairings.blockWeight (1 : Matrix κ κ ℝ) a) univ =
      (((univ : Finset (Equiv.Perm ι)).filter
        (fun σ => ∀ i, σ (σ i) = i ∧ σ i ≠ i ∧ a (σ i) = a i)).card : ℝ) := by
  let T := (univ : Finset (Finpartition (univ : Finset ι))).filter IsPairing
  let w := WickPairings.blockWeight (1 : Matrix κ κ ℝ) a
  have hfilter : (univ : Finset (Equiv.Perm ι)).filter
      (fun σ => ∀ i, σ (σ i) = i ∧ σ i ≠ i ∧ a (σ i) = a i) =
      univ.filter (isMatching a) := by
    ext σ
    simp [isMatching]
  rw [hfilter, card_matchings]
  change (∑ P ∈ T, ∏ b ∈ P.parts, w b) = ((T.filter (matchingBlocks a)).card : ℝ)
  have hc : ((T.filter (matchingBlocks a)).card : ℝ) =
      ∑ P ∈ T.filter (matchingBlocks a), (1 : ℝ) := by simp
  rw [hc, sum_filter (s := T)]
  refine sum_congr rfl fun P hP => ?_
  have hpair := (mem_filter.mp hP).2
  have hw {i j : ι} : w {i, j} = if a i = a j then 1 else 0 := by
    unfold w
    rw [WickPairings.blockWeight_pair _ (by simp [Matrix.IsSymm]) a]
    exact Matrix.one_apply
  by_cases ha : matchingBlocks a P
  · rw [ite_eq_left ha]
    apply prod_eq_one
    intro b hb
    obtain ⟨i, j, _, rfl⟩ := card_eq_two.mp (hpair b hb)
    rw [hw, ite_eq_left (ha _ hb i (by simp) j (by simp))]
  · rw [ite_eq_right ha]
    unfold matchingBlocks at ha
    push Not at ha
    obtain ⟨b, hb, i, hi, j, hj, hij⟩ := ha
    apply prod_eq_zero hb
    obtain ⟨l, r, _, rfl⟩ := card_eq_two.mp (hpair b hb)
    rw [hw, ite_eq_right]
    intro he
    have hs (x : ι) (hx : x ∈ ({l, r} : Finset ι)) : a x = a l := by
      rcases mem_insert.mp hx with rfl | hx
      · rfl
      · rw [mem_singleton.mp hx, he]
    exact hij ((hs i hi).trans (hs j hj).symm)

end

end SigmaModel.Bg.SphereMomentProof

