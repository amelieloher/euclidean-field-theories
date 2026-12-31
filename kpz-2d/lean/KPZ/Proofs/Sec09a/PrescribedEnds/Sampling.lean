module

import KPZ.Proofs.Common.SquareIndex
public import KPZ.Defs.Sec09a.Crossing
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Function.Floor

/-!
# Noise marginal and recorded indices of the sampled path

The first projection of the sampled joint law is the original white noise law
in the setup of Section 9.2. Thus keeping the sampled path in the
original construction preserves the independence of past and crossing noise
needed in the proof of Lemma 9.6.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {d v N : ℝ}

public theorem probability_sampled_fst (hd : 0 < d) (hv : 0 ≤ v) (hN : 2 ≤ N)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) :
    IsProbabilityMeasure (heightSampledLaw η d v P ξ N) ∧
      MeasurePreserving (Prod.fst : Ω × Path → Ω) (heightSampledLaw η d v P ξ N) P := by
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
  have hν : IsMarkovKernel ν := by dsimp [ν]; infer_instance
  let I := Icc 1 (N - 1)
  have he := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
    0 N (by simpa only [zero_add] using hN)).1
  have hm : ∀ᵐ ω ∂P, pathMass η d v ξ I 0 N ν 1 ω ≠ 0 ∧
      pathMass η d v ξ I 0 N ν 1 ω ≠ ⊤ := by
    filter_upwards [he] with ω hω
    have h := hω 0 0
    simp only [twoEndedMass, zero_add] at h
    change mass η d v ξ I 0 N ν ω = _ at h
    rw [mass_eq_pathMass] at h
    rw [h]
    exact ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
  have h := (pathMassMeasurability η d v ⊤ hd hv le_top Ω P ξ hξ 0 N
    (by linarith) I measurableSet_Icc ν hν 1 measurable_const).2 hm
  have hEq : heightSampledLaw η d v P ξ N = pathSampledLaw η d v P ξ I 0 N ν 1 :=
    sampledLaw_eq_pathSampledLaw (η := η) (d := d) (v := v) P ξ I 0 N ν
  exact ⟨hEq.symm ▸ h.1, ⟨measurable_fst, hEq.symm ▸ h.2.1⟩⟩

end KPZ.PrescribedEnds
