module

public import SigmaModel.Proofs.Spin.Contraction.OutputWeights
public import SigmaModel.Proofs.Spin.Contraction.FixedPoleCoordinates

/-!
# Output chart geometry for SpinCentredContraction

L3439. Small chords place the output in the hemisphere and on the clipping
plateau. The same scaled projections provide the mean and derivative
quadratic weights.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

/-- A quadratic bound for the scaled tangent coordinates in terms of the size. -/
theorem output_coords_size {S : Finset Lattice} {n : ℕ} (o : S)
    (q : Config S n) {g b J : ℝ} (hg : 0 < g) (hb : 0 < spinNoise b) (hJ : 0 < J)
    (y : S) :
    ‖g⁻¹ • spinProj (q o : Amb n) (q y : Amb n)‖ ≤
      J * ((spinSize o b J q).toReal - 1) * (spinNoise b / g) *
        euclNorm (y.1 - o.1) ^ 2 := by
  obtain ⟨_, H⟩ := spinSize_chord_weight o hb hJ q
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
  refine (mul_le_mul_of_nonneg_left ((spinProj_chord_le _ _).trans (H y))
    (inv_nonneg.mpr hg.le)).trans_eq ?_
  ring

end SigmaModel.SpinContraction
