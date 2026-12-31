module

public import SigmaModel.Statements.FieldLocal.Topology
public import SigmaModel.Proofs.Bg.Laws.Wasserstein.HNegSeparable

/-!
# Continuous distribution testing for `FieldLocalClosed` (L8313)



-/

public section

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace SigmaModel

namespace FieldLocalProof

theorem continuous_pairing {n : ℕ} {ε : ℝ} (g : 𝓢(E2, ℂ)) :
    Continuous (fun u : HNeg n ε => u.toDistr g) := by
  let V := EuclideanSpace ℂ (Fin n)
  have heval : Continuous fun f : 𝓢'(E2, V) => f g := continuous_eval_const g
  have hbessel := (TemperedDistribution.besselPotential E2 V (-(-ε))).continuous
  have hLp := (Lp.toTemperedDistributionCLM V (volume : Measure E2) 2).continuous
  have htoLp := (BesselPotentialSpace.toLpₗᵢ E2 V (-ε) 2).continuous
  simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply,
    Lp.toTemperedDistributionCLM_apply, BesselPotentialSpace.besselPotential_neg_toLp_eq]
    using heval.comp (hbessel.comp (hLp.comp htoLp))

theorem secondCountable_path (n : ℕ) (ε T : ℝ) : SecondCountableTopology (PathSpace n ε T) := by
  let : SecondCountableTopology (HNeg n ε) := Bg.HNegSeparable.proof n ε
  infer_instance

theorem continuous_path_pairing {n : ℕ} {ε T : ℝ} (j : ℕ) (t : Set.Icc (0 : ℝ) T)
    (g : 𝓢(E2, ℂ)) : Continuous (fun u : ℕ → PathSpace n ε T => (u j t).toDistr g) :=
  (continuous_pairing g).comp ((continuous_eval_const t).comp (continuous_apply j))

end FieldLocalProof

end SigmaModel
