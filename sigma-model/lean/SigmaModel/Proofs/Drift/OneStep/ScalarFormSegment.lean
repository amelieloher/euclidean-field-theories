module

public import SigmaModel.Proofs.Drift.OneStep.ScalarPath
public import SigmaModel.Proofs.Drift.OneStep.SchurLineTransfer

/-!
# Scalar form segments and difference directions

L2410–L2418. A segment between two class forms lies in the
class. Their difference has zero affine coefficient when the
two affine coefficients agree.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftMapRegularity

theorem scalarForm_segment {h : ℝ} (hh : 0 < h) {F : FormClass} {k k' : Lattice → ℝ}
    (hk : IsDriftScalar F h 0 k) (hk' : IsDriftScalar F h 0 k')
    (hF : IsForm F k) (hF' : IsForm F k') (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsDriftScalar F h 0 (scalarMix k k' t) := by
  have he : scalarMix k k' t = (1-t) • k + t • k' := by rfl
  have hs := scalar_weighted_add (scalar_weighted_smul hk.1 (1-t))
    (scalar_weighted_smul hk'.1 t)
  have hAbs {q : Lattice → ℝ} (hq : Summable (fun x => |q x| * Real.exp (h*latticeSize x))) :
      Summable q := by
    refine hq.of_norm_bounded fun x => ?_
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  refine ⟨he.symm ▸ hs, ?_, ?_, scalarMix k k' t,
    form_mix hh.le hk.1 hk'.1 hF hF' t ht ht', he.symm ▸ hs, ?_⟩
  · rw [he]
    change (∑' x, ((1-t) * k x + t * k' x)) = 0
    rw [((hAbs hk.1).mul_left (1-t)).tsum_add ((hAbs hk'.1).mul_left t)]
    simp only [tsum_mul_left, hk.2.1, hk'.2.1, mul_zero, add_zero]
  · intro x
    simp only [scalarMix, (hk.2.2.1 x).1, (hk.2.2.1 x).2, (hk'.2.2.1 x).1,
      (hk'.2.2.1 x).2, and_self]
  · simp [driftStripNorm, driftStripSymbol]

end SigmaModel.DriftMapOneStepBounds
