module

public import SigmaModel.Statements.Ends.Search
public import SigmaModel.Proofs.Replace.Annular.Geometry
public import SigmaModel.Proofs.Moves.PairTrace.Geometry

/-!
# CompactMassBoundary (P2:L1653)

The boundaries at the integer radii `2l ≤ m ≤ 3l` have disjoint bonds, all inside the square
of radius `4l`. So the smallest of these `l + 1` boundary powers is at most the fraction `1/l`
of the power of that square.
-/

public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.CompactMassBoundary

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
private theorem boundary_disjoint (y : Site R R) {a b : ℕ} (h : a < b) :
    Disjoint (boundaryBonds y a) (boundaryBonds y b) := by
  rw [Finset.disjoint_left]
  intro e ha hb
  have h₁ := (insideBonds_mem.mp ha).1
  have h₂ := (insideBonds_mem.mp hb).1
  exact (Finset.mem_sdiff.mp h₂).2
    (PairTrace.ball_subset y (by omega : a ≤ b - 1) (Finset.mem_sdiff.mp h₁).1)

private theorem sum_boundary_le (q : Config (Site R R) 3) (y : Site R R) (l : ℕ) :
    ∑ m ∈ Finset.Icc (2 * l) (3 * l), boundaryPower q y m p ≤ squarePower q y (4 * l) := by
  have hsq : squarePower q y (4 * l) =
      ∑ e ∈ insideBonds (ball y (4 * l)), chord q e ^ p := by
    unfold squarePower
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp [insideBonds_mem]
  have hd : (Finset.Icc (2 * l) (3 * l) : Set ℕ).PairwiseDisjoint (boundaryBonds y) := by
    intro a _ b _ hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact boundary_disjoint y h
    · exact (boundary_disjoint y h).symm
  unfold boundaryPower
  rw [hsq, ← Finset.sum_biUnion hd]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · rw [Finset.biUnion_subset]
    intro m hm
    have h := (Finset.mem_Icc.mp hm).2
    exact (boundaryBonds_subset y m).trans
      (annular_insideBonds_mono (PairTrace.ball_subset y (by omega)))
  · intro e _ _
    exact Real.rpow_nonneg (norm_nonneg _) _

end SigmaModel.CompactMassBoundary

namespace SigmaModel

open CompactMassBoundary

theorem CompactMassBoundary.proof : CompactMassBoundary.Stmt := by
  intro R _ l hl _ q y
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.Icc (2 * l) (3 * l))
    (fun m => boundaryPower q y m p) (Finset.nonempty_Icc.mpr (by omega))
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hm
  refine ⟨m, h₁, h₂, ?_, ?_, ?_⟩
  · have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    have hnn : 0 ≤ boundaryPower q y m p :=
      Finset.sum_nonneg fun e _ => Real.rpow_nonneg (norm_nonneg _) _
    have hs := (Finset.card_nsmul_le_sum _ _ _ hmin).trans (sum_boundary_le q y l)
    rw [Nat.card_Icc, nsmul_eq_mul] at hs
    have hc : (l : ℝ) ≤ ((3 * l + 1 - 2 * l : ℕ) : ℝ) := by
      exact_mod_cast (show l ≤ 3 * l + 1 - 2 * l by omega)
    rw [le_div_iff₀ hlpos, mul_comm]
    exact (mul_le_mul_of_nonneg_right hc hnn).trans hs
  · intro e he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
    exact PairTrace.ball_subset y (by omega) (insideBonds_mem.mp he).1
  · intro e he
    exact edge_touches_inner y m (by omega) e (Finset.mem_filter.mp he).2

end SigmaModel
