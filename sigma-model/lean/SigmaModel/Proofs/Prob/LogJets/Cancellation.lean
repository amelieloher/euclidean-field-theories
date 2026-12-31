module

public import SigmaModel.Statements.Prob.Calculus
public import SigmaModel.Proofs.Bg.Gauss2.Cumulants.PartitionMoments
import SigmaModel.Proofs.Bg.Gauss2.Wick.PartitionSum

/-!
# Cancellation of the logarithmic partition polynomial

`ProbLogJetCancellation`, P2:L2293–2297.
Moment–cumulant inversion and splitting of partition sums from Paper 1
(L6542–6554, L2050) implement the cancellation for formal jets.
-/

public section

open Finset SigmaModel.Bg.Cumulants SigmaModel.Bg.WickPairings

namespace SigmaModel

theorem ProbLogJetCancellation.proof : ProbLogJetCancellation.Stmt := by
  classical
  intro J _ s a b z hab ha hb hcover hz hfactor
  have hcut (t : Finset J) (ht : t ⊆ s) : t \ (t ∩ a) = t ∩ b := by
    ext i
    simp only [mem_sdiff, mem_inter]
    constructor
    · rintro ⟨hi, hia⟩
      have his := ht hi
      rw [← hcover, mem_union] at his
      exact ⟨hi, his.resolve_left (fun h => hia ⟨hi, h⟩)⟩
    · rintro ⟨hi, hib⟩
      exact ⟨hi, fun h => (disjoint_left.mp hab h.2) hib⟩
  let K (t : Finset J) :=
    (if t ⊆ a then subsetCumulant z t else 0) +
    (if t ⊆ b then subsetCumulant z t else 0)
  have hK (t : Finset J) (ht : t ⊆ s) : partitionSum K t = z t := by
    rw [hfactor t ht, ← sum_partition_subsetCumulant z (t ∩ a) hz,
      ← sum_partition_subsetCumulant z (t ∩ b) hz]
    change partitionSum K t =
      partitionSum (subsetCumulant z) (t ∩ a) * partitionSum (subsetCumulant z) (t ∩ b)
    rw [← hcut t ht, ← partitionSum_split (subsetCumulant z) (subsetCumulant z) inter_subset_left]
    rw [hcut t ht]
    apply partitionSum_congr
    intro c hc _
    simp only [K, subset_inter_iff, hc, true_and]
  have hsa : a ⊆ s := hcover ▸ subset_union_left
  have hsb : b ⊆ s := hcover ▸ subset_union_right
  have hna : ¬ s ⊆ a := by
    obtain ⟨i, hi⟩ := hb
    exact fun h => (disjoint_left.mp hab (h (hsb hi))) hi
  have hnb : ¬ s ⊆ b := by
    obtain ⟨i, hi⟩ := ha
    exact fun h => (disjoint_left.mp hab hi) (h (hsa hi))
  change subsetCumulant z s = 0
  rw [subsetCumulant_unique z K s (ha.mono hsa) hz hK]
  simp [K, hna, hnb]

end SigmaModel
