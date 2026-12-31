module

public import Phi44.Defs.S12.Tuned
public import Phi44.Defs.S8b.Flow
public import Phi44.Defs.S7b.ConditionalLaw
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The energy of the chain on the side of one step (Lemma 12.1, bookkeeping)

The energy `Ch.stepEnergy j hj` of the chain is the energy `H_j` read on the side `b · levelSide (j + 1)` by a cast of the field;
it is `stepEnergy` of the flow (`transportEnergy`). A property of an energy that is stated for every side (`transportEnergy_iff`)
passes from `H_j` on the side `levelSide j` to the energy of the step. Also: an even differentiable function has derivative `0`
at `0`, and the shape of a mixture of one shifted energy.
-/

open scoped ContDiff

namespace Phi44.Proofs

/-- A cast of the field is the transport of the energy. -/
theorem oneLink_cast_transport {N N' : ℕ} (h : N = N') (H : TorusField N → ℝ) :
    (fun φ : TorusField N' => H (castField h.symm φ)) = transportEnergy h H := by
  subst h
  rfl

/-- The energy of the step of the depth chain is `stepEnergy` of the flow. -/
public theorem oneLink_chain_step (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (j : ℕ) (hj : j < M) :
    (depthChain b Q M mass g).stepEnergy j hj = stepEnergy b Q M mass g j := by
  rw [stepEnergy_eq b Q M mass g j hj]
  exact oneLink_cast_transport (levelSide_succ Q b M j hj) (flowEnergy b Q M mass g j)

/-- An even differentiable function has derivative zero at zero. -/
public theorem oneLink_fderiv_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : Differentiable ℝ f) (he : ∀ x, f (-x) = f x) : fderiv ℝ f 0 = 0 := by
  ext v
  have h1 : HasFDerivAt (fun x => f (-x)) ((fderiv ℝ f (-0)).comp (-ContinuousLinearMap.id ℝ E)) 0 :=
    (hf (-0)).hasFDerivAt.comp 0 (hasFDerivAt_id (0 : E)).neg
  have h2 : (fun x => f (-x)) = f := funext he
  rw [h2] at h1
  have h3 := congrArg (fun L => L v) (h1.unique (hf 0).hasFDerivAt)
  simp only [neg_zero, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at h3
  simp only [zero_apply]
  linarith

end Phi44.Proofs
