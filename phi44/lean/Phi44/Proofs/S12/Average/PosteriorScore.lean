module

public import Phi44.Defs.S12.Links
public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S12.EChain.Potentials
import Phi44.Proofs.S12.EChain.Tilt
import Phi44.Proofs.S7b.Gibbs.Moments

/-!
# The score identities for the two observation kernels

Step 3 of Proposition 12.7 (paper lines 4254–4256). Differentiating
the normalized posterior gives the centered score of the Gaussian
observation.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Matrix

namespace Phi44.Proofs.Average

private theorem score_eval {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (B : Y → ((X → ℝ) →L[ℝ] ℝ)) (z : X → ℝ) (i : Y) :
    (∑ y, (B y).smulRight (ContinuousLinearMap.proj y : (Y → ℝ) →L[ℝ] ℝ)) z (Pi.single i 1) = B i z := by
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- At every coarse field, the derivative of the block posterior is
the posterior covariance with the corresponding block average. -/
public theorem block_posterior_score {b N : ℕ} [NeZero b] [NeZero N]
    (V : TorusField (b * N) → ℝ) (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hC : ∀ s, HessianGE c (conditionalPotential b V s)) (F : TorusField (b * N) → ℂ)
    (hF : MemLp F 2 (conditionalLaw b V 0)) :
    let T (s : TorusField N) := ∫ z, F z ∂conditionalLaw b V s
    Differentiable ℝ T ∧ ∀ s y,
      partialAt T y s = ∫ z, ((blockAvg b N *ᵥ z) y -
        ∫ w, (blockAvg b N *ᵥ w) y ∂conditionalLaw b V s) • F z ∂conditionalLaw b V s := by
  intro T
  have he (s : TorusField N) := gibbsLawExpMoments (TorusSite (b * N))
    (conditionalPotential b V s) c hc ((EChain.blockPotential_smooth hV s).of_le (by simp)) (hC s)
  let : IsProbabilityMeasure (conditionalLaw b V 0) :=
    show IsProbabilityMeasure (gibbsLaw (conditionalPotential b V 0)) from (he 0).1.isProbabilityMeasure
  have htilt := EChain.blockLaw_tilt V fun s => (he s).1
  obtain ⟨hd, hp⟩ := EChain.tiltGradientL2 (μ := conditionalLaw b V 0) (he 0).2.2 (EChain.blockTilt b N) hF
  have hB (z : TorusField (b * N)) (y : TorusSite N) :
      EChain.blockTilt b N z (Pi.single y 1) = (blockAvg b N *ᵥ z) y := by
    rw [EChain.blockTilt, score_eval, calcBlockCoordinate_apply]
  simpa only [T, htilt, hB] using And.intro hd hp

/-- In the spin posterior the score has the additional factor (64),
from the precision in the first observation. -/
public theorem spin_posterior_score (hW : SpinPotential.Regular.Stmt) {N : ℕ} [NeZero N]
    {mass g : ℝ} (hg : 0 < g) (hm : 0 < 64 + mass)
    (F : TorusField N → ℂ) (hF : MemLp F 2 (spinConditionalLaw N mass g 0)) :
    Differentiable ℝ (spinCondExp N mass g F) ∧ ∀ s y,
      partialAt (spinCondExp N mass g F) y s =
        ∫ z, (64 * z y - ∫ w, 64 * w y ∂spinConditionalLaw N mass g s) • F z
          ∂spinConditionalLaw N mass g s := by
  have hh := hW N mass g hg (0 : TorusField N)
  have he := gibbsLawExpMoments (TorusSite N) (spinPotential N mass g 0) _ hm
    (hh.1.contDiff.of_le (by simp)) hh.2
  let : IsProbabilityMeasure (spinConditionalLaw N mass g 0) :=
    show IsProbabilityMeasure (gibbsLaw (spinPotential N mass g 0)) from he.1.isProbabilityMeasure
  have htilt := EChain.spinLaw_tilt he.1
  obtain ⟨hd, hp⟩ := EChain.tiltGradientL2 (μ := spinConditionalLaw N mass g 0) he.2.2 (EChain.spinTilt N) hF
  have hB (z : TorusField N) (y : TorusSite N) :
      EChain.spinTilt N z (Pi.single y 1) = 64 * z y := by
    unfold EChain.spinTilt
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y]
    · ring_nf
      simp
    · intro j _ hj
      simp [hj]
    · simp
  have hh' : spinCondExp N mass g F = fun s => ∫ z, F z ∂spinConditionalLaw N mass g s := rfl
  rw [hh']
  simpa only [htilt, hB] using And.intro hd hp

end Phi44.Proofs.Average
