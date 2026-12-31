module

public import Phi44.Defs.S1314.Symbol
import Phi44.Proofs.S1314.Analytic.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Nearest-neighbor phases of a torus wave (a copy of `Phi44.Proofs.P1.OU.MomentumCharacter`)

The two phases that occur in the bond terms of (e.Hp) are the ratios of
the torus character at neighboring sites, including across the periodic
boundary.
-/

open scoped ComplexConjugate

namespace Phi44.Proofs.Odd.Copy

variable {L : ℕ} [NeZero L]

private theorem ou_phase_prod (j x : TorusSite L) :
    Complex.exp (wavePhase j x * Complex.I) = ∏ k, ZMod.stdAddChar (j k * x k) := by
  simp only [wavePhase]
  have hc (k : Fin 4) : ZMod.stdAddChar (j k * x k) =
      Complex.exp (((2 * Real.pi * (((j k).val * (x k).val : ℕ) : ℝ) / L : ℝ) : ℂ) * Complex.I) := by
    have hcast : (((↑((j k).val * (x k).val) : ℤ) : ZMod L)) = j k * x k := by simp
    rw [← hcast, ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  simp_rw [hc, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]

/-- Translating the argument of a wave by a site multiplies its phase by
the character at that site. -/
public theorem ou_phase_add (j x y : TorusSite L) :
    Complex.exp (wavePhase j (x + y) * Complex.I) =
      Complex.exp (wavePhase j x * Complex.I) * Complex.exp (wavePhase j y * Complex.I) := by
  simp only [ou_phase_prod, Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

end Phi44.Proofs.Odd.Copy
