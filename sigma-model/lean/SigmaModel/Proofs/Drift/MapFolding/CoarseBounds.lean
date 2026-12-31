module

public import SigmaModel.Proofs.Drift.MapFolding.FoldEstimate
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Defs.Step.Prefix

/-!
# Schur edge decay in block coordinates

The bounds of L2317–L2325 provide an absolutely summable exponential
majorant for every covariance or prediction displacement in L2435.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapFold

theorem covariance_block_bound {g : StepGrid} (hg : g.IsLawful)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (C : Lattice → Lattice → ℝ)
    (hC : ∀ x y, |C x y| ≤ A * (g.side : ℝ) ^ 2 *
      Real.exp (-c * euclNorm (x - y) / g.side))
    (k l z : Lattice) :
    |C k (g.mat *ᵥ z + l)| ≤
      (A * (g.side : ℝ) ^ 2 * Real.exp (c * euclNorm (k - l) / g.side)) *
        Real.exp (-c * euclNorm z) := by
  have hs : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have hu : g.mat *ᵥ z = (k - l) - (k - (g.mat *ᵥ z + l)) := by abel
  have hnorm : (g.side : ℝ) * euclNorm z ≤
      euclNorm (k - l) + euclNorm (k - (g.mat *ᵥ z + l)) := by
    calc
      _ = euclNorm ((k - l) - (k - (g.mat *ᵥ z + l))) :=
        (hg.euclNorm_mat z).symm.trans (congrArg euclNorm hu)
      _ ≤ _ := by
        simpa only [sub_eq_add_neg, ObsTorus.euclNorm_neg] using
          ObsTorus.euclNorm_add_le (k - l) (-(k - (g.mat *ᵥ z + l)))
  have hle : -c * euclNorm (k - (g.mat *ᵥ z + l)) / g.side ≤
      c * euclNorm (k - l) / g.side + -c * euclNorm z := by
    apply (div_le_iff₀ hs).mpr
    rw [add_mul, div_mul_cancel₀ _ hs.ne']
    have h := mul_le_mul_of_nonneg_left hnorm hc
    linarith only [h]
  refine (hC _ _).trans ?_
  rw [mul_assoc (A * (g.side : ℝ) ^ 2), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (mul_nonneg hA (sq_nonneg _))

theorem prediction_block_bound {g : StepGrid} (hg : g.IsLawful) {A c : ℝ}
    (C : Lattice → Lattice → ℝ)
    (hR : ∀ x Y, |g.pred C x Y| +
      (g.side : ℝ) * (∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y|) ≤
      A * Real.exp (-c * euclNorm (g.index x - Y)))
    (k : g.block) (z : Lattice) :
    |g.pred C k z| ≤ A * Real.exp (-c * euclNorm z) := by
  have h := hR k z
  rw [(ObsFold.mem_block hg k).mp k.property, zero_sub, ObsTorus.euclNorm_neg] at h
  exact (le_add_of_nonneg_right (by positivity)).trans h

end SigmaModel.DriftMapFold
