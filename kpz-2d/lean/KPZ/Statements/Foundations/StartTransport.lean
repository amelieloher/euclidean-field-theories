module

public import KPZ.Defs.ValueAlong
public import KPZ.Statements.Foundations.JointLaws

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- Transport from a random start of the same law (not numbered in the paper). It is used in
Steps 6 and 7 of the proof of Lemma 8.11, Step 2 of the proof of Proposition 10.5 and the proof of
Lemma 10.10. The paper changes the realization of the initial height and samples from the
reference law m^y_(u−s)(H_s) ⊗ δ_y. The joint law of that height, the active
noise, the normalizing mass and the sampled path is independent of the
realization. Including the mass allows the signal test to be transferred
together with its log mass. Only periodicity and independence from the active
noise are needed for the law comparison. Kernels may be specified almost surely,
as in `StationaryRemoval`. -/
def SampledLawCongrStartLaw.Stmt : Prop :=
  ∀ (η : Mollifier) (l : ℝ≥0∞), l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (ξ' : NoiseSpace l → Ω' → ℝ), IsRegularWhiteNoise l ξ' P' →
  ∀ (d v : ℝ), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
  ∀ (s u : ℝ), s < u → ∀ I : Set ℝ, MeasurableSet I → I ⊆ Set.Icc s u →
  ∀ (y : Plane) (H : Ω → Height) (H' : Ω' → Height),
    Measurable H → Measurable H' → P.map H = P'.map H' →
    (∀ᵐ ω ∂P, IsPeriodic l (H ω)) → (∀ᵐ ω ∂P', IsPeriodic l (H' ω)) →
    let S := I ×ˢ (Set.univ : Set Plane)
    Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ S) P →
    Indep (MeasurableSpace.comap H' inferInstance) (noiseSigma ξ' S) P' →
    ∀ (ν : Kernel Ω (Plane × Plane)) (ν' : Kernel Ω' (Plane × Plane)),
      IsMarkovKernel ν → IsMarkovKernel ν' →
      (∀ᵐ ω ∂P, ν ω = (maximiser (u - s) (H ω) y).prod (Measure.dirac y)) →
      (∀ᵐ ω ∂P', ν' ω = (maximiser (u - s) (H' ω) y).prod (Measure.dirac y)) →
      IsProbabilityMeasure (sampledLaw η d v P ξ I s u ν) ∧
      IsProbabilityMeasure (sampledLaw η d v P' ξ' I s u ν') ∧
      (sampledLaw η d v P ξ I s u ν).map
        (fun q : Ω × Path =>
          (H q.1, (fun h => ξ (restrictTest S h) q.1), mass η d v ξ I s u ν q.1, q.2)) =
      (sampledLaw η d v P' ξ' I s u ν').map
        (fun q : Ω' × Path =>
          (H' q.1, (fun h => ξ' (restrictTest S h) q.1), mass η d v ξ' I s u ν' q.1, q.2))

end KPZ.Foundations
