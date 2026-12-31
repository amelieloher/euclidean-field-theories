module

public import Phi44.Proofs.S12.EChain.Classical
public import Phi44.Proofs.S7b.Calc.Image

/-! The spin posterior of paper line 3861 and the block posterior (1173)
are both linear tilts of their zero-field versions. -/

open MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs.EChain

/-- Pair the block average of the fine field with the coarse field. -/
@[expose] public noncomputable def blockTilt (b N : ℕ) [NeZero b] [NeZero N] :
    TorusField (b * N) →L[ℝ] (TorusField N →L[ℝ] ℝ) :=
  ∑ y : TorusSite N, (calcBlockCoordinate b N y).smulRight (ContinuousLinearMap.proj y)

public theorem blockLaw_tilt {b N : ℕ} [NeZero b] [NeZero N] (V : TorusField (b * N) → ℝ)
    (hD : ∀ s, HasGibbsDensity (conditionalPotential b V s)) (s : TorusField N) :
    (conditionalLaw b V 0).tilted (fun z => blockTilt b N z s) = conditionalLaw b V s := by
  convert calcConditional_tilt V s hD using 2
  funext z
  simp only [blockTilt, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, mul_comm]

public theorem blockPotential_smooth {b N : ℕ} [NeZero b] [NeZero N] {V : TorusField (b * N) → ℝ}
    (hV : HasBoundedHigherDerivs V) (s : TorusField N) : ContDiff ℝ ∞ (conditionalPotential b V s) := by
  unfold conditionalPotential
  simp_rw [← calcBlockCoordinate_apply]
  have hv := hV.contDiff
  fun_prop

/-- The pairing with the coarse spin observation uses the coefficient 64 from line 3861. -/
@[expose] public noncomputable def spinTilt (L : ℕ) [NeZero L] :
    TorusField L →L[ℝ] (TorusField L →L[ℝ] ℝ) :=
  ∑ y : TorusSite L, (64 : ℝ) • (ContinuousLinearMap.proj y).smulRight (ContinuousLinearMap.proj y)

public theorem spinLaw_tilt {L : ℕ} [NeZero L] {mass g : ℝ}
    (hD : HasGibbsDensity (spinPotential L mass g 0)) (s : TorusField L) :
    (spinConditionalLaw L mass g 0).tilted (fun z => spinTilt L z s) = spinConditionalLaw L mass g s := by
  rw [spinConditionalLaw, gibbsLaw, tilted_tilted hD.1, spinConditionalLaw, gibbsLaw]
  congr 1
  funext z
  rw [Pi.add_apply, congrFun (spinPotential_eq_tilt mass g s) z]
  unfold tiltedPotential
  rw [neg_sub]
  simp only [spinTilt, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Matrix.smul_apply, Matrix.one_apply]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y]
  · simp only [ite_true, mul_one]
    ring
  · intro j _ hj
    simp only [ite_eq_right (Ne.symm hj), mul_zero, zero_mul]
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

end Phi44.Proofs.EChain
