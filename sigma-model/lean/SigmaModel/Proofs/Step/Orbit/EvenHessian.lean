module

public import SigmaModel.Proofs.Step.Orbit.EvenTaylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! The axial test identifies the Hessian along tangent affine arrays (L1859–L1864). -/

public section

namespace SigmaModel.Orbit

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At the center of an even germ, a curve's second derivative tests the Hessian
only on its initial velocity. -/
theorem even_second_curve {f : E → F} {q : ℝ → E} (hf : ContDiffAt ℝ 2 f 0)
    (he : (fun v => f (-v)) =ᶠ[𝓝 0] f) (hq : ContDiffAt ℝ 2 q 0) (h0 : q 0 = 0) :
    iteratedDeriv 2 (f ∘ q) 0 =
      fderiv ℝ (fderiv ℝ f) 0 (deriv q 0) (deriv q 0) := by
  have h₁ := even_odd_jet_zero (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    he (by decide : Odd 1)
  have hzero : fderiv ℝ f 0 = 0 := by
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_one, h₁, norm_zero]
  rw [iteratedDeriv_vcomp_two (by rw [h0]; exact hf) hq, h0, hzero]
  simp [iteratedFDeriv_two_apply]

/-- The curried second derivative is bounded by the second-order multilinear jet. -/
theorem even_hessian_norm (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  
end SigmaModel.Orbit
