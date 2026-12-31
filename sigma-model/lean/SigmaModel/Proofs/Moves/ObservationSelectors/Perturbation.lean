module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Flow
public import SigmaModel.Proofs.Ends.Geometry
public import SigmaModel.Proofs.Moves.PenaltyJets.Increment
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Perturbations of the spin-flow tests for CompactObservationSelectors
P2:L1736–1738.

The flow is uniformly Lipschitz in its initial spin on a bounded time interval.
A local test can be compared to a chart field by splicing its inner read sites,
using the guard on one extra layer of bonds.
-/

public section

open Set SigmaModel.Compact SigmaModel.MovesInitialSelectors

namespace SigmaModel.CompactObservationSelectors

noncomputable section

/-- Uniform variation with respect to the initial spin, for bounded total flow time. -/
theorem flowSphere_lipschitz_uniform {n : ℕ} (hn : 3 ≤ n) (T : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (a : ℝ), |a| ≤ T → ∀ z q v : Sph n,
      ‖(flowSphere hn a z q : Amb n) - flowSphere hn a z v‖ ≤ K * ‖(q : Amb n) - v‖ := by
  let F := flowFamily hn T
  let S := F.K ×ˢ Metric.sphere (0 : Amb n) 1
  have hS : IsCompact S := F.compact.prod (isCompact_sphere _ _)
  have hmem (a : ℝ) (ha : |a| ≤ T) (z q : Sph n) :
      ((a, (z : Amb n)), (q : Amb n)) ∈ S := ⟨flowFamily_mem hn ha z, q.2⟩
  have hs : S ⊆ F.V := fun x hx =>
    (F.spec x.1 hx.1 x.2 (norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp hx.2]; norm_num))).1
  have hloc : LocallyLipschitzOn S F.G := by
    intro x hx
    have hc : ContDiffAt ℝ 1 F.G x :=
      (F.smooth.contDiffAt (F.isOpen_V.mem_nhds (hs hx))).of_le (by simp)
    obtain ⟨K, U, hU, hK⟩ := hc.exists_lipschitzOnWith
    exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact hS
  refine ⟨max 1 (K : ℝ), le_max_left _ _, fun a ha z q v => ?_⟩
  have he (u : Sph n) : F.G ((a, (z : Amb n)), (u : Amb n)) =
      (flowSphere hn a z u : Amb n) := by
    have h := (F.spec (a, (z : Amb n)) (flowFamily_mem hn ha z) (u : Amb n)
      (norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere]; norm_num))).2
    rw [flowFamily_g] at h
    have hu : unitSpin (u : Amb n) (norm_ne_zero_iff.mp (by
        rw [norm_eq_of_mem_sphere]; norm_num)) = u := by
      apply Subtype.ext
      change ‖(u : Amb n)‖⁻¹ • (u : Amb n) = u
      rw [norm_eq_of_mem_sphere, inv_one, one_smul]
    rwa [hu] at h
  have h := hK.dist_le_mul _ (hmem a ha z q) _ (hmem a ha z v)
  rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), he q, he v] at h
  simp only [dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Changing the two endpoints of a bond changes its chord by the sum of the displacements. -/
theorem abs_chord_sub_le {R n : ℕ} [NeZero R] (q v : Config (Site R R) n) (e : Bond R) :
    |chord q e - chord v e| ≤ ‖(q e.1 : Amb n) - v e.1‖ + ‖(q e.tip : Amb n) - v e.tip‖ := by
  unfold chord
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [show ((q e.1 : Amb n) - q e.tip) - ((v e.1 : Amb n) - v e.tip) =
    ((q e.1 : Amb n) - v e.1) - ((q e.tip : Amb n) - v e.tip) by abel]
  exact norm_sub_le _ _

/-- Use the local field on the chosen sites and the chart field on their complement. -/
@[expose] def splice {X : Type*} [DecidableEq X] {n : ℕ}
    (A : Finset X) (q v : Config X n) : Config X n :=
  fun x => if x ∈ A then v x else q x

/-- The bonds touched by a splice are short if they were short on a one-step buffer. -/
theorem splice_chord_le {R n : ℕ} [NeZero R] (hR : 3 ≤ R) {A : Finset (Site R R)}
    {q v : Config (Site R R) n} {u w : ℝ} (hw : 0 ≤ w)
    (hnear : ∀ x ∈ neighbourhood A 1, ‖(v x : Amb n) - q x‖ ≤ w)
    (hlocal : ∀ e : Bond R, e.1 ∈ neighbourhood A 1 → e.tip ∈ neighbourhood A 1 → chord v e ≤ u)
    (e : Bond R) (he : e.1 ∈ A ∨ e.tip ∈ A) :
    chord (splice A q v) e ≤ u + 2 * w := by
  have ha : e.1 ∈ neighbourhood A 1 := by
    rcases he with h | h
    · exact mem_nbhd.mpr ⟨e.1, h, by simp [siteDist]⟩
    · exact mem_nbhd.mpr ⟨e.tip, h, (CompactPenaltyRegularity.siteDist_tip hR e).le⟩
  have hb : e.tip ∈ neighbourhood A 1 := by
    rcases he with h | h
    · refine mem_nbhd.mpr ⟨e.1, h, ?_⟩
      rw [Bg.PathGeometry.dist_comm]
      exact (CompactPenaltyRegularity.siteDist_tip hR e).le
    · exact mem_nbhd.mpr ⟨e.tip, h, by simp [siteDist]⟩
  have hdist (x : Site R R) (hx : x ∈ neighbourhood A 1) :
      ‖(splice A q v x : Amb n) - v x‖ ≤ w := by
    by_cases h : x ∈ A
    · simpa only [splice, h, ite_true, sub_self, norm_zero] using hw
    · rw [splice, ite_eq_right h, norm_sub_rev]
      exact hnear x hx
  linarith [(abs_le.mp (abs_chord_sub_le (splice A q v) v e)).2,
    hdist e.1 ha, hdist e.tip hb, hlocal e ha hb]

end
end SigmaModel.CompactObservationSelectors
