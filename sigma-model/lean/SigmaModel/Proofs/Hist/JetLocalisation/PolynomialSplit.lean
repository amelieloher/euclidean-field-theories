module

public import SigmaModel.Proofs.Hist.JetLocalisation.PartitionSplit
public import SigmaModel.Proofs.Hist.JetLocalisation.PartitionBound

/-! The partition polynomial of unmixed derivative groups, P2:L2278–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

variable {ι : Type*} [DecidableEq ι] {A D : Finset ι}

/-- Assign each group its side's jet and set the mixed groups to zero. -/
@[expose] noncomputable def splitFactor (A D : Finset ι) (a b : Finset ι → ℝ)
    (K : Finset ι) : ℝ :=
  if K ⊆ A then a K else if K ⊆ D then b K else 0

theorem partitionPolynomial_split {S T : Finset ι} (h : Disjoint A D) (hS : S ⊆ A)
    (hT : T ⊆ D) (a b : Finset ι → ℝ) :
    (∑ Q : Finpartition (S ∪ T), ∏ K ∈ Q.parts, splitFactor A D a b K) =
      (∑ Q : Finpartition S, ∏ K ∈ Q.parts, a K) *
      (∑ Q : Finpartition T, ∏ K ∈ Q.parts, b K) := by
  classical
  let m (Q : Finpartition (S ∪ T)) := ∀ K ∈ Q.parts, K ⊆ S ∨ K ⊆ T
  let f (Q : Finpartition (S ∪ T)) := ∏ K ∈ Q.parts, splitFactor A D a b K
  have hs (Q : Finpartition (S ∪ T)) (hQ : ¬ m Q) : f Q = 0 := by
    change ¬ (∀ K ∈ Q.parts, K ⊆ S ∨ K ⊆ T) at hQ
    push Not at hQ
    obtain ⟨K, hK, hnS, hnT⟩ := hQ
    have hKS : ¬ K ⊆ A := by
      intro hk
      apply hnS
      intro i hi
      rcases Finset.mem_union.mp (Q.le hK hi) with hiS | hiT
      · exact hiS
      · exact (Finset.disjoint_left.mp h (hk hi) (hT hiT)).elim
    have hKT : ¬ K ⊆ D := by
      intro hk
      apply hnT
      intro i hi
      rcases Finset.mem_union.mp (Q.le hK hi) with hiS | hiT
      · exact (Finset.disjoint_left.mp h (hS hiS) (hk hi)).elim
      · exact hiT
    exact Finset.prod_eq_zero hK (by simp only [splitFactor, ite_eq_right hKS, ite_eq_right hKT])
  have hsum : (∑ Q : Finpartition (S ∪ T), f Q) = ∑ Q : {Q // m Q}, f Q.1 := by
    have hz : (∑ q : {Q // ¬ m Q}, f q.1) = 0 := Finset.sum_eq_zero (fun q _ => hs q q.2)
    rw [← Fintype.sum_subtype_add_sum_subtype m f, hz, add_zero]
  change (∑ Q, f Q) = _
  rw [hsum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun x : Finpartition S × Finpartition T =>
    (∏ K ∈ x.1.parts, a K) * ∏ K ∈ x.2.parts, b K)]
  refine (Fintype.sum_equiv (partitionSplit (h.mono hS hT)) _ _ ?_).symm
  rintro ⟨P, Q⟩
  change (∏ K ∈ P.parts, a K) * (∏ K ∈ Q.parts, b K) =
    ∏ K ∈ P.parts ∪ Q.parts, splitFactor A D a b K
  rw [Finset.prod_union (mergePartitions_parts_disjoint (h.mono hS hT) P Q)]
  congr 1
  · exact Finset.prod_congr rfl fun K hK => (ite_eq_left ((P.le hK).trans hS)).symm
  · refine Finset.prod_congr rfl fun K hK => ?_
    have hD := (Q.le hK).trans hT
    have hA : ¬ K ⊆ A := by
      obtain ⟨i, hi⟩ := Q.nonempty_of_mem_parts hK
      exact fun h' => Finset.disjoint_left.mp h (h' hi) (hD hi)
    simp only [splitFactor, ite_eq_right hA, ite_eq_left hD]

end SigmaModel.HistoryJetLocalisation



