module

public import SigmaModel.Proofs.Drift.MapFolding.NormalizeDiagram
import SigmaModel.Proofs.Drift.MapFolding.CoarseBounds
import SigmaModel.Proofs.Obs.Energy.Geometry
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Defs.Step.Prefix

/-!
# Uniform edge majorants at L2317–2325

The covariance entries have one uniformly bounded pair of block digits.
The prediction and deterministic coarse edge share the same decay rate.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapFold

theorem covariance_edge_bound {g : StepGrid} (hg : g.IsLawful)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (C : Lattice → Lattice → ℝ)
    (hC : ∀ x y, |C x y| ≤ A * (g.side : ℝ) ^ 2 *
      Real.exp (-c * euclNorm (x - y) / g.side))
    (u v : DiagramEndpoint) (z : Lattice) :
    |planeCovarianceEdge hg C u v z| ≤
      A * (g.side : ℝ) ^ 2 * Real.exp (4 * c) * Real.exp (-c * euclNorm z) := by
  let k := slotBlockOffset hg u.offset
  let l := slotBlockOffset hg v.offset
  have hk := ObsEnergy.block_diameter hg ((ObsFold.mem_block hg _).mp k.property)
  have hl := ObsEnergy.block_diameter hg ((ObsFold.mem_block hg _).mp l.property)
  have hs : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have hn : euclNorm (k.val - l.val) ≤ 4 * g.side := by
    rw [sub_eq_add_neg]
    have h := ObsTorus.euclNorm_add_le k.val (-l.val)
    rw [ObsTorus.euclNorm_neg] at h
    linarith
  refine (covariance_block_bound hg hA hc C hC k l z).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (sq_nonneg _))
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ hs).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hn hc]

theorem outer_edge_bound {g : StepGrid} (hg : g.IsLawful) {A c : ℝ} (hA : 0 ≤ A)
    (C : Lattice → Lattice → ℝ)
    (hP : ∀ x Y, |g.pred C x Y| +
      (g.side : ℝ) * (∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y|) ≤
        A * Real.exp (-c * euclNorm (g.index x - Y)))
    (u : DiagramExternalEndpoint) (hu : |u.weight| ≤ 1) (z : Lattice) :
    |planeExternalEdge hg (g.pred C) u z| ≤ max A 1 * Real.exp (-c * euclNorm z) := by
  unfold planeExternalEdge
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) hu).trans ?_
  cases h : u.fine
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hz : z = 0
    · subst z
      simp [euclNorm]
    · rw [ite_eq_right hz, abs_zero]
      exact mul_nonneg (hA.trans (le_max_left _ _)) (Real.exp_pos _).le
  · simp only [ite_true]
    exact (prediction_block_bound hg C hP (slotBlockOffset hg u.offset) z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

theorem outer_edge_bound_scaled {g : StepGrid} (hg : g.IsLawful) {A c : ℝ}
    (hA : 0 ≤ A) (C : Lattice → Lattice → ℝ)
    (hP : ∀ x Y, |g.pred C x Y| +
      (g.side : ℝ) * (∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y|) ≤
        A * Real.exp (-c * euclNorm (g.index x - Y)))
    (u : DiagramExternalEndpoint) (z : Lattice) :
    |planeExternalEdge hg (g.pred C) u z| ≤
      max A 1 * |u.weight| * Real.exp (-c * euclNorm z) := by
  let u' : DiagramExternalEndpoint := {u with weight := 1}
  have h := outer_edge_bound hg hA C hP u' (by simp [u']) z
  have he : planeExternalEdge hg (g.pred C) u z =
      planeExternalEdge hg (g.pred C) u' z * u.weight := by
    simp [planeExternalEdge, u']
  rw [he, abs_mul]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by ring)

end SigmaModel.DriftMapFold

