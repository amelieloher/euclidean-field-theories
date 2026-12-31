module

public import Phi44.Defs.S1314.Symbol
import Phi44.Proofs.S1314.Analytic.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Nearest-neighbor phases of a torus wave

The two phases that occur in the bond terms of (e.Hp) are the ratios of
the torus character at neighboring sites, including across the periodic
boundary.
-/

open scoped ComplexConjugate

namespace Phi44.Proofs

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

private theorem ou_phase_unit (j : TorusSite L) (k : Fin 4) :
    Complex.exp (wavePhase j (unitSite k) * Complex.I) =
      Complex.exp (Complex.I * (torusMomentumBZ j k : ℂ)) := by
  rw [ou_phase_prod, exp_I_torusMomentumBZ_eq]
  have hprod : ∏ c, ZMod.stdAddChar (j c * (unitSite k : TorusSite L) c) =
      ZMod.stdAddChar (j k) := by
    rw [Finset.prod_eq_single k]
    · simp [unitSite]
    · intro i _ hi
      simp [unitSite, hi]
    · simp
  rw [hprod, ← show (((j k).val : ℤ) : ZMod L) = j k by simp, ZMod.stdAddChar_coe]
  simp only [torusMomentum]
  push_cast
  ring_nf

/-- Translating the argument of a wave by a site multiplies its phase by
the character at that site. -/
public theorem ou_phase_add (j x y : TorusSite L) :
    Complex.exp (wavePhase j (x + y) * Complex.I) =
      Complex.exp (wavePhase j x * Complex.I) * Complex.exp (wavePhase j y * Complex.I) := by
  simp only [ou_phase_prod, Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

/-- At every site the change of phase across either orientation of a bond
is bounded by the absolute Brillouin-zone momentum component. -/
public theorem ou_phase_bond_sub_le (j x : TorusSite L) (k : Fin 4) :
    ‖Complex.exp (wavePhase j x * Complex.I) -
      Complex.exp (wavePhase j (x + unitSite k) * Complex.I)‖ ≤ |torusMomentumBZ j k| ∧
    ‖Complex.exp (wavePhase j x * Complex.I) -
      Complex.exp (wavePhase j (x - unitSite k) * Complex.I)‖ ≤ |torusMomentumBZ j k| := by
  have hplus (y : TorusSite L) :
      ‖Complex.exp (wavePhase j y * Complex.I) -
        Complex.exp (wavePhase j (y + unitSite k) * Complex.I)‖ ≤ |torusMomentumBZ j k| := by
    rw [ou_phase_add, ou_phase_unit]
    conv_lhs => arg 1; lhs; rw [← mul_one (Complex.exp (wavePhase j y * Complex.I))]
    rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_sub_rev]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine ⟨hplus x, ?_⟩
  rw [norm_sub_rev]
  let e : TorusSite L := unitSite k
  have he : (x - e) + e = x := sub_add_cancel _ _
  have hb := hplus (x - e)
  change ‖Complex.exp (wavePhase j (x - e) * Complex.I) -
    Complex.exp (wavePhase j ((x - e) + e) * Complex.I)‖ ≤ _ at hb
  rw [he] at hb
  exact hb

end Phi44.Proofs
