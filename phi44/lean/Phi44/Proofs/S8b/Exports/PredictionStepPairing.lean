module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S8b.Exports.PredictionKernels
import Phi44.Proofs.S8b.Exports.PredictionDuality
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# One-step prediction pairing

Transport a pairing with a test wave backwards through the
observations of Proposition 8.22, paper line 2682.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

public theorem exports_level_probability (hD : FlowDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M + 1) :
    IsProbabilityMeasure ((depthChain b Q M mass g).extLaw e) := by
  obtain ⟨hspin, _, hlevel, _⟩ := hD b Q M mass g hg
  cases e with
  | zero => exact hspin.isProbabilityMeasure
  | succ j => exact (hlevel j (by omega)).isProbabilityMeasure

public theorem exports_stepLaw_probability (hD : FlowDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M)
    (φ : TorusField ((depthChain b Q M mass g).extSide (e + 1))) :
    IsProbabilityMeasure ((depthChain b Q M mass g).stepLaw e he φ) := by
  let C := depthChain b Q M mass g
  obtain ⟨_, hspin, _, hstep⟩ := hD b Q M mass g hg
  cases e with
  | zero => exact (hspin φ).isProbabilityMeasure
  | succ j =>
    have hj : j < M := by omega
    have hEn : C.stepEnergy j hj = stepEnergy b Q M mass g j := by
      rw [stepEnergy_eq _ _ _ _ _ _ he]
      funext x
      have hh {n n' : ℕ} (h : n = n') (f : TorusField n → ℝ) (x : TorusField n') :
          f (castField h.symm x) = transportEnergy h f x := by subst n'; rfl
      exact hh _ _ _
    have hG := (stepDomain_iff_hasGibbsDensity _ _).mp (hstep j he)
    have hprob : IsProbabilityMeasure
        (conditionalLaw b (C.stepEnergy j hj) φ) := by
      rw [hEn]
      exact (hG φ).isProbabilityMeasure
    change IsProbabilityMeasure
      ((conditionalLaw b (C.stepEnergy j hj) φ).map (castField (C.side_step j hj).symm))
    apply (Measure.isProbabilityMeasure_map_iff ?_).mpr hprob
    have hm {n n' : ℕ} (h : n = n') : Measurable (castField h : TorusField n → TorusField n') := by
      subst n'; exact measurable_id
    exact (hm _).aemeasurable

public theorem exports_stepForward_probability (C : ObservationChain) (e : ℕ) (he : e ≤ C.M)
    (x : TorusField (C.extSide e)) : IsProbabilityMeasure (C.stepForward e he x) := by
  unfold ObservationChain.stepForward
  infer_instance

/-- Pairing duality across two successive observations. -/
public theorem exports_one_step_pairing (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M) :
    let C := depthChain b Q M mass g
    ∀ (f : TorusField (C.extSide e) → ℂ) (v : TorusField (C.extSide (e + 1)) → ℂ),
      MemLp f 2 (C.extLaw e) → MemLp v 2 (C.extLaw (e + 1)) →
      (∫ x, conj (f x) * (∫ y, v y ∂C.stepForward e he x) ∂C.extLaw e) =
        ∫ y, conj (∫ x, f x ∂C.stepLaw e he y) * v y ∂C.extLaw (e + 1) := by
  let C := depthChain b Q M mass g
  dsimp only
  intro f v hf hv
  have _hμ := exports_level_probability hD b Q M mass g hg e (by omega)
  have _hν := exports_level_probability hD b Q M mass g hg (e + 1) (by omega)
  obtain ⟨hmF, hmB⟩ := exports_measurable_step_joint_kernels b Q M mass g e he
  let J := (C.extLaw e).bind (fun x => (C.stepForward e he x).map fun y => (x, y))
  have hJ : J = (C.extLaw (e + 1)).bind (fun y => (C.stepLaw e he y).map fun x => (x, y)) :=
    hCons b Q M mass g hg e he
  have hF := exports_stepForward_probability C e he
  have hB := exports_stepLaw_probability hD b Q M mass g hg e he
  have hfst : J.map Prod.fst = C.extLaw e := exports_forward_graph_fst _ _ hmF hF
  have hsnd : J.map Prod.snd = C.extLaw (e + 1) :=
    (congrArg (fun μ => μ.map Prod.snd) hJ).trans (exports_backward_graph_snd _ _ hmB hB)
  exact exports_joint_pairing _ _ J _ _ hmF hmB hF hB rfl hJ hfst hsnd f v hf hv

end Phi44.Proofs
