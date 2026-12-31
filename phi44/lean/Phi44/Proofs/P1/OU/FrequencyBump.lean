module

public import Phi44.Proofs.P1.OU.RealFourierProfile
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# Real even Fourier cutoff

The same smooth compactly supported bump is used to remove high and
low frequencies.
-/

open Filter Set Topology Metric

namespace Phi44.Proofs

/-- The radial cutoff equals one on the unit ball and is supported
inside the ball of radius two. -/
@[expose] public noncomputable def ouFrequencyBump : ContDiffBump (0 : Space) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- The compact smooth frequency cutoff has temperate growth. -/
public theorem ou_frequency_bump_temperate : (ouFrequencyBump : Space → ℝ).HasTemperateGrowth :=
  (ouFrequencyBump.hasCompactSupport.toSchwartzMap ouFrequencyBump.contDiff).hasTemperateGrowth

private theorem ou_frequency_bump_scaled_temperate (r : ℝ) :
    (fun p : Space => ouFrequencyBump (r • p)).HasTemperateGrowth :=
  ou_frequency_bump_temperate.comp (r • ContinuousLinearMap.id ℝ Space).hasTemperateGrowth

/-- Multiplication by the expanding real cutoff preserves the Schwartz
space. -/
@[expose] public noncomputable def ouCutoffSpectrum (r : ℝ) (F : SchwartzMap Space ℂ) : SchwartzMap Space ℂ :=
  SchwartzMap.smulLeftCLM (𝕜 := ℝ) ℂ (fun p : Space => ouFrequencyBump (r • p)) F

/-- Value of the cutoff spectrum. -/
public theorem ou_cutoff_spectrum_apply (r : ℝ) (F : SchwartzMap Space ℂ) (p : Space) :
    ouCutoffSpectrum r F p = ouFrequencyBump (r • p) • F p :=
  SchwartzMap.smulLeftCLM_apply_apply (ou_frequency_bump_scaled_temperate r) F p

end Phi44.Proofs
