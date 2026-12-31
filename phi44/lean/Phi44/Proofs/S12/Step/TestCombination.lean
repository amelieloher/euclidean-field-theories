module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S8b.Exports.ProjectionBounds

/-! The projection and subtraction of the two tested identities,
paper lines 4385–4393. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Phi44.Proofs.S12Step

open TwoGrad

variable {N : ℕ} {μ : Measure (TorusField N)}
variable {Y F z : TorusField N → ℂ}

/-- For a perpendicular test, the force can be paired after projection. -/
theorem pairing_perpPart (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) (hz : MemLp z 2 μ)
    (horth : l2Inner μ Y z = 0) : l2Inner μ z (perpPart μ Y F) = l2Inner μ z F := by
  let c : ℂ := l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ)
  have he : perpPart μ Y F = F - c • Y := rfl
  have hzY : ⟪hz.toLp z, hY.toLp Y⟫_ℂ = 0 := by
    rw [← inner_conj_symm, ← scalar_pairing_eq hY hz, horth, map_zero]
  have hLp : MemLp (perpPart μ Y F) 2 μ := exports_memLp_perpPart hY hF
  rw [scalar_pairing_eq hz hLp, scalar_pairing_eq hz hF]
  have hconv : hLp.toLp (perpPart μ Y F) = hF.toLp F - c • hY.toLp Y := by
    rw [← MemLp.toLp_const_smul c hY, ← MemLp.toLp_sub hF (hY.const_smul c)]
    rfl
  rw [hconv, inner_sub_right, inner_smul_right, hzY, mul_zero, sub_zero]

/-- At inverse mobility one, subtract the old tested equation and the source. -/
theorem tested_combination {a a' B t ell R : ℂ} {mean old grad grad' inc force pred source : ℂ}
    (ht : t / ell = R⁻¹)
    (hmain : mean / ell - grad = a * B * force + pred)
    (hold : grad' = old / ell - inc - (a' - 1) * B * force)
    (hsource : source = B * force + pred) :
    mean / R - t * source =
      t * ((a - a') * B * force) + old / R - t * inc + t * (grad - grad') := by
  have h : mean / ell - source =
      (a - a') * B * force + old / ell - inc + (grad - grad') := by
    linear_combination hmain + hold - hsource
  have scale (u : ℂ) : t * (u / ell) = u / R := by
    rw [← mul_div_assoc, mul_comm t, mul_div_assoc, ht, div_eq_mul_inv]
  calc
    _ = t * (mean / ell - source) := by rw [mul_sub, scale]
    _ = _ := by rw [h, mul_add, mul_sub, mul_add, scale]

end Phi44.Proofs.S12Step
