module

public import Phi44.Proofs.S12.Metric.JointLaw
public import Phi44.Proofs.S12.Metric.NativeFormStep

/-!
# The level laws on the native sides of a step

Transporting an energy and the corresponding Gibbs law along an
equality of sides gives the same native law. This allows the (S3)
and (S4) estimates to be used in the one-step joint calculation.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace Phi44.Proofs

/-- Transporting a Gibbs law agrees with transporting its energy. -/
public theorem metric_transport_gibbsLaw {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (H : TorusField N → ℝ) :
    (gibbsLaw H).map (castField h) = gibbsLaw (transportEnergy h H) := by
  subst N'
  exact Measure.map_id

/-- The two marginals of the native joint law, written as Gibbs laws
of the native energies. -/
public theorem metric_joint_native_marginals (C : ObservationChain) (j : ℕ) (hj : j < C.M)
    (hH : Measurable (C.stepEnergy j hj))
    (hprob : ∀ s, IsProbabilityMeasure (conditionalLaw C.b (C.stepEnergy j hj) s))
    (hμ : IsProbabilityMeasure (C.extLaw (j + 1 + 1)))
    (hcons : (C.extLaw (j + 1)).bind
      (fun φ => (C.stepForward (j + 1) (by omega) φ).map fun φ' => (φ, φ')) =
      (C.extLaw (j + 1 + 1)).bind
      (fun φ' => (C.stepLaw (j + 1) (by omega) φ').map fun φ => (φ, φ'))) :
    let τ := (C.extLaw (j + 1 + 1)) ⊗ₘ metric_conditionalKernel hH
    τ.map Prod.snd = gibbsLaw (C.stepEnergy j hj) ∧ τ.map Prod.fst = gibbsLaw (C.H (j + 1)) := by
  intro τ
  have hh := metric_joint_law_marginals C j hj hH hprob hμ hcons
  refine ⟨hh.1.trans ?_, hh.2⟩
  have heq : C.stepEnergy j hj = transportEnergy (C.side_step j hj) (C.H j) := by
    refine congrArg (C.H j ∘ ·) ?_
    have he {a a' : ℕ} (h : a = a') :
        castField h.symm = fun φ => φ ∘ siteCast h := by subst a'; rfl
    exact he _
  rw [heq]
  exact metric_transport_gibbsLaw _ _

end Phi44.Proofs
