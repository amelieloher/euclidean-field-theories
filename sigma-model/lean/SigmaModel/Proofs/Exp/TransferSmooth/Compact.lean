module

public import SigmaModel.Proofs.Exp.TransferSmooth.Jet
public import Mathlib.Topology.Compactness.Compact

/-! Compact parameter bounds for `DensityTransferSmooth` (L1514). -/

public section

namespace SigmaModel.TransferSmooth

open Filter Set
open scoped Topology

variable {P E W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- On a compact set of auxiliary coordinates, pointwise open smoothness gives one
parameter neighborhood and one derivative bound. -/
theorem compact_parameter_jet (K : Set E) (hK : IsCompact K) (f : P × E → W) (r : ℕ)
    (h : ∀ y ∈ K, ContDiffAt ℝ r f (0, y)) :
    ∃ ε > 0, ∃ C ≥ 1, ∀ x ∈ Metric.ball (0 : P) ε, ∀ y ∈ K,
      ContDiffAt ℝ r f (x, y) ∧ ∀ j ≤ r, ‖iteratedFDeriv ℝ j f (x, y)‖ ≤ C := by
  let U := {p : P × E | ContDiffAt ℝ r f p}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨s, hs, hfs⟩ := (show ContDiffAt ℝ r f p from hp).contDiffOn le_rfl (by simp)
    obtain ⟨t, hts, hto, hpt⟩ := mem_nhds_iff.mp hs
    exact Filter.mem_of_superset (hto.mem_nhds hpt) fun q hq =>
      (hfs.mono hts).contDiffAt (hto.mem_nhds hq)
  have hsub : ({0} : Set P) ×ˢ K ⊆ U := by
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    change p = 0 at hp
    subst p
    exact h y hy
  obtain ⟨V, O, hVo, _, h0V, hKO, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU hsub
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo 0 (h0V rfl)
  have hε' : Metric.closedBall (0 : P) (ε / 2) ⊆ V :=
    fun p hp => hεV (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hp).trans_lt (by linarith)))
  let S := Metric.closedBall (0 : P) (ε / 2) ×ˢ K
  have hS : IsCompact S := (isCompact_closedBall _ _).prod hK
  have hSU : S ⊆ U := fun p hp => hprod ⟨hε' hp.1, hKO hp.2⟩
  have hfs : ContDiffOn ℝ r f U :=
    fun _ hp => (show ContDiffAt ℝ r f _ from hp).contDiffWithinAt
  let J := fun p => ∑ j ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ j f p‖
  have hc : ContinuousOn J S := by
    apply continuousOn_finsetSum
    intro j hj
    have hjr : (j : WithTop ℕ∞) ≤ r := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have ht := (hfs.continuousOn_iteratedFDerivWithin hjr hU.uniqueDiffOn)
    apply (ht.norm.mono hSU).congr
    intro p hp
    change ‖iteratedFDeriv ℝ j f p‖ = ‖iteratedFDerivWithin ℝ j f U p‖
    rw [iteratedFDerivWithin_of_isOpen j hU (hSU hp)]
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
  refine ⟨ε / 2, by positivity, max 1 C, le_max_left _ _, ?_⟩
  intro x hx y hy
  have hp : (x, y) ∈ S := ⟨Metric.ball_subset_closedBall hx, hy⟩
  refine ⟨hSU hp, fun j hj => ?_⟩
  have hn : 0 ≤ J (x, y) := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hJ := (hC (x, y) hp).trans (le_max_right 1 C)
  rw [Real.norm_of_nonneg hn] at hJ
  exact (Finset.single_le_sum (fun k _ => norm_nonneg (iteratedFDeriv ℝ k f (x, y)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans hJ

end SigmaModel.TransferSmooth
