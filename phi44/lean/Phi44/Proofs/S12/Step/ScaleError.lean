module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.Cubic.ChainContraction

/-! Scale the conditional fluctuation by the deterministic factor
one over the response length, as in line 4381. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

theorem sq_bound_of_sqrt {s : ℝ≥0∞} (hs : s ≠ ∞) {A : ℝ}
    (h : Real.sqrt s.toReal ≤ A) : s ≤ ENNReal.ofReal (A ^ 2) := by
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hh
  exact (ENNReal.ofReal_toReal hs).symm.trans_le (ENNReal.ofReal_le_ofReal hh)

theorem spin_fluctuation_scale (C : ObservationChain) (j : ℕ) (hj : j ≤ C.M)
    (F : TorusField (C.side 0) → ℂ) (R : ℝ) (hR : 0 < R)
    (ν : Measure (TorusField (C.side j))) :
    let U := fun φ => F φ / (R : ℂ)
    (∫⁻ ψ, ∫⁻ φ, ‖U φ - C.spinsTo j hj U ψ‖ₑ ^ 2 ∂C.spinsLawGiven j hj ψ ∂ν) =
      ENNReal.ofReal (R⁻¹ ^ 2) *
        (∫⁻ ψ, ∫⁻ φ, ‖F φ - C.spinsTo j hj F ψ‖ₑ ^ 2 ∂C.spinsLawGiven j hj ψ ∂ν) := by
  intro U
  have he : U = fun φ => (R : ℂ)⁻¹ * F φ := funext fun _ => by
    dsimp only [U]
    rw [div_eq_mul_inv, mul_comm]
  have hscale : ‖(R : ℂ)⁻¹‖ₑ ^ 2 = ENNReal.ofReal (R⁻¹ ^ 2) := by
    rw [← Complex.ofReal_inv, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ENNReal.ofReal_pow (inv_nonneg.mpr hR.le)]
  simp_rw [he, cubic_spinsTo_const_mul, ← mul_sub, enorm_mul, mul_pow, hscale]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end Phi44.Proofs.S12Step
