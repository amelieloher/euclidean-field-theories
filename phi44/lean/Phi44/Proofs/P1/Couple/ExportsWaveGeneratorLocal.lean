module

public import Phi44.Proofs.P1.Couple.ExportsWaveLocal
public import Phi44.Defs.S8b.Waves
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Generator pairing with a linear wave

The generator and the normalized wave are given at paper lines 2476–2478.
The pairing `⟨Y, -𝓛Y⟩ = 1` is the first identity on line 2629.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate ContDiff

namespace Phi44.Proofs.CoupleLocal

variable {N : ℕ} [NeZero N]

/-- On a wave, the second-order term of the generator is zero. -/
public theorem exports_generator_wave (H : TorusField N → ℝ) (j : TorusSite N) (φ : TorusField N) :
    generator H (wave j) φ = -∑ x, (sitePartial x H φ : ℂ) * waveCoeff j x := by
  have hp (x : TorusSite N) : partialAt (wave j) x = fun _ => waveCoeff j x :=
    funext (exports_partialAt_wave j x)
  simp only [generator, hp]
  simp only [partialAt, fderiv_const_apply, zero_apply, zero_sub, Finset.sum_neg_distrib]

end Phi44.Proofs.CoupleLocal
