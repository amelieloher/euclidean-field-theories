module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.StepCCont.Polynomial
import Phi44.Proofs.S8a.StepCCont.Hessian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # High derivatives of the fine-scale residual -/

open Matrix
open scoped ContDiff

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t r g : ℝ} {H : TorusField N → ℝ}

/-- The residual differs from the original energy by terms of degree at
most four, so its derivatives of orders six and eight agree with those
of the original energy. -/
public theorem stepCCont_residual_high {k : ℕ} (hk : 4 < k) (hH : ContDiff ℝ k H)
    (z : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (stepVr b m N ν t r g H) z xs = derivEntry k H z xs := by
  let Q := refQuad b m N ν t
  let M := massQuad b m N ν t
  let P := quarticPart b m N ν t g
  let H₀ := fun x => H x - (ν * r) • M x
  have hQ : ContDiff ℝ k Q :=
    (stepCCont_quadratic_smooth ((refCov b m N ν t)⁻¹)).of_le (by simp)
  have hM : ContDiff ℝ k M :=
    (stepCCont_quadratic_smooth (refInvDerivT b m N ν t)).of_le (by simp)
  have hP : ContDiff ℝ k P := stepCCont_quartic_smooth.of_le (by simp)
  have hM' := hM.const_smul (ν * r)
  have h₀ : ContDiff ℝ k H₀ := hH.sub hM'
  have hc : ContDiff ℝ k (fun _ : TorusField N => H₀ 0) := contDiff_const
  have hq : iteratedFDeriv ℝ k Q z = 0 := stepCCont_quad_deriv_zero (by omega) _ z
  have hm : iteratedFDeriv ℝ k M z = 0 := stepCCont_quad_deriv_zero (by omega) _ z
  have hp : iteratedFDeriv ℝ k P z = 0 := stepCCont_quartic_deriv_zero hk z
  change iteratedFDeriv ℝ k (fun w => H₀ w - H₀ 0 - Q w - P w) z
    (fun i => Pi.single (xs i) 1) = _
  rw [fun_iteratedFDeriv_sub_apply ((h₀.sub hc).sub hQ).contDiffAt hP.contDiffAt,
    fun_iteratedFDeriv_sub_apply (h₀.sub hc).contDiffAt hQ.contDiffAt,
    fun_iteratedFDeriv_sub_apply h₀.contDiffAt hc.contDiffAt,
    show iteratedFDeriv ℝ k H₀ z = iteratedFDeriv ℝ k H z -
      iteratedFDeriv ℝ k (fun w => (ν * r) • M w) z from
      fun_iteratedFDeriv_sub_apply hH.contDiffAt hM'.contDiffAt,
    iteratedFDeriv_const_smul_apply' hM.contDiffAt, hq, hm, hp, smul_zero]
  have hc0 : iteratedFDeriv ℝ k (fun _ : TorusField N => H₀ 0) z = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    rw [Nat.add_comm 1 i, iteratedFDeriv_succ_const, Pi.zero_apply]
  simp only [hc0, sub_zero, derivEntry]

end Phi44.Proofs
