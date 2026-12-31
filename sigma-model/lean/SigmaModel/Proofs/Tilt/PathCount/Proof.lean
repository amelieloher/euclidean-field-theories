module

public import SigmaModel.Statements.Tilt.PathParts
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Tilt.PathCount.General
import SigmaModel.Proofs.Tilt.PathCount.Steps

/-!
# `TiltPathCount` (P2:L5733–5740): the sum over the paths from one block

A block of the reference grid has at most `L²` children with weights of sum one, so by concavity
the sum of their `p`th powers is at most `L^{2(1-p)}`; the exceptional choices are grouped by the
size of the set of labels. The second assertion is the same sum with all weights one.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel.TiltPathCount

/-- The reference grids have no remainder. -/
theorem reference_fine (s : Schedule) (hs : s.Valid) (l : Fin s.J) :
    (s.grid hs true l).fine = (s.grid hs true l).L * (s.grid hs true l).coarse := by
  have h : s.J - l.val = (s.J - (l.val+1)) + 1 := by
    have := l.isLt
    omega
  change referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J l =
    s.L * referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J (l+1)
  unfold referenceSide
  rw [h, pow_succ]
  ring

/-- A block of a reference grid has at most `L²` sites. -/
theorem card_reference_block {s : Schedule} {hs : s.Valid} (l : Fin s.J) (hL : 10 ≤ s.L)
    (z : (s.grid hs true l).Y) : (((s.grid hs true l).block z).card : ℝ) ≤ (s.L:ℝ)^2 := by
  have hLg : 0 < (s.grid hs true l).L := by
    change 0 < s.L
    omega
  exact_mod_cast card_block_le _ hLg (reference_fine s hs l) z

/-- The `p`th powers of the weights of the children of a block of the reference grid. -/
theorem sum_Q_rpow_le {s : Schedule} {hs : s.Valid} (l : Fin s.J)
    (hg : (s.grid hs true l).Legal) (hL : 10 ≤ s.L) {φ : ℝ → ℝ} (hφ : IsBump φ) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (z : (s.grid hs true l).Y) :
    ∑ x ∈ (s.grid hs true l).block z, ((s.grid hs true l).Q φ z x)^p ≤
      (s.L:ℝ)^(2*(1-p)) := by
  have hsum : ∑ x ∈ (s.grid hs true l).block z, (s.grid hs true l).Q φ z x = 1 := by
    rw [← CompactGridFacts.Q_sum hφ hg hL z]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have h : (s.grid hs true l).index x ≠ z := fun h =>
      hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [Grid.Q, Grid.raw, h]
  refine (sum_rpow_le _ _ (fun x _ => CompactGridFacts.Q_nonneg hφ _ _ _) hsum p hp hp1 _
    (card_reference_block l hL z)).trans (le_of_eq ?_)
  rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_two]

end SigmaModel.TiltPathCount

namespace SigmaModel

open SigmaModel.TiltPathCount

/-- The sum over the paths from one block, and the count of these paths (P2:L5733–5740). -/
theorem TiltPathCount.proof : TiltPathCount.Stmt := by
  classical
  intro s hs D hleg hL φ hφ p hp hp1 lo hi hle m K hK y
  refine ⟨fun f hf => ?_, ?_⟩
  · refine sum_paths_le D m
      (fun l z A x => if A.card = 0 then ((s.grid hs true l).Q φ z x)^p else f l A.card)
      (fun l z A x => ?_) _ lo hi hle (fun l hl z => ?_) y
    · split_ifs
      · exact Real.rpow_nonneg (CompactGridFacts.Q_nonneg hφ _ _ _) _
      · exact hf _ _
    · exact sum_choices_le D m l z (fun x => ((s.grid hs true l).Q φ z x)^p) (f l) (hf l) _ (K l)
        (sum_Q_rpow_le l (hleg l) hL hφ p hp.le hp1 z) (hK l hl z)
  · have h := sum_paths_le D m (fun _ _ _ _ => 1) (fun _ _ _ _ => zero_le_one)
      (fun l => (s.L:ℝ)^2 + ∑ a ∈ Finset.Icc 1 m, K l^a) lo hi hle (fun l hl z => ?_) y
    · simpa using h
    · have hcard : ∑ _x ∈ (s.grid hs true l).block z, (1:ℝ) ≤ (s.L:ℝ)^2 := by
        simpa using card_reference_block l hL z
      have h := sum_choices_le D m l z (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) _ (K l)
        hcard (hK l hl z)
      simpa only [ite_self, mul_one] using h

end SigmaModel
