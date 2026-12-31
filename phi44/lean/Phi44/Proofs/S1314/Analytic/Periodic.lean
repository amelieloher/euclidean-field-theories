module

public import Phi44.Statements.S1314.InfVol
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Periodic momentum representatives

The real identification in Lemma 13.8 uses the Brillouin zone of Lemma
13.7. The phases identify momenta that differ by coordinatewise periods.
-/

public section

open MeasureTheory

namespace Phi44.Proofs

theorem exp_I_add_period (z : ℂ) (n : ℤ) :
    Complex.exp (Complex.I * (z + (2 * Real.pi : ℝ) * (n : ℂ))) =
      Complex.exp (Complex.I * z) := by
  have he : Complex.I * (z + (2 * Real.pi : ℝ) * (n : ℂ)) =
      Complex.I * z + (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every real momentum has a representative in the closed Brillouin zone. -/
theorem exists_brillouin_representative (p : Fin 4 → ℝ) :
    ∃ q ∈ brillouinZone, ∃ n : Fin 4 → ℤ, ∀ k, p k = q k + (2 * Real.pi) * n k := by
  let q := fun k : Fin 4 => toIocMod Real.two_pi_pos (-Real.pi) (p k)
  have hq k := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (p k)
  have hp k := (toIocMod_eq_iff (hp := Real.two_pi_pos)).mp (rfl : _ = q k)
  choose n hn using fun k => (hp k).2
  refine ⟨q, ⟨fun k => (hq k).1.le, fun k => (hq k).2.trans_eq (by ring)⟩, n, ?_⟩
  intro k
  simpa only [zsmul_eq_mul, mul_comm (2 * Real.pi)] using hn k

/-- The two torus momentum representatives have the same phase in each
forward shift. -/
theorem exp_I_torusMomentumBZ_eq {L : ℕ} [NeZero L] (j : TorusSite L) (k : Fin 4) :
    Complex.exp (Complex.I * (torusMomentumBZ j k : ℂ)) =
      Complex.exp (Complex.I * (torusMomentum j k : ℂ)) := by
  simp only [torusMomentumBZ, torusMomentum, ZMod.valMinAbs_def_pos]
  split_ifs with h
  · rw [Int.cast_natCast]
  · have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
    have he : 2 * Real.pi * (↑((j k).val - (L : ℤ)) : ℝ) / L =
        2 * Real.pi * ((j k).val : ℝ) / L + (2 * Real.pi) * (-1 : ℤ) := by
      push_cast
      field_simp
      ring
    rw [he, Complex.ofReal_add]
    have hh := exp_I_add_period ((2 * Real.pi * ((j k).val : ℝ) / L : ℝ) : ℂ) (-1)
    push_cast at hh ⊢
    exact hh

private theorem momentumDot_add_period (p : Fin 4 → ℝ) (n : Fin 4 → ℤ) (x : Site) :
    momentumDot (fun k => p k + (2 * Real.pi) * n k) x =
      momentumDot p x + (2 * Real.pi) * ((∑ k, n k * x k : ℤ) : ℝ) := by
  simp only [momentumDot, add_mul, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The infinite-volume symbol is periodic directly from its Fourier phases. -/
theorem dynSymbol_add_period {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → Ω → Field)
    (P : Measure Ω) (R : ℝ) (p : Fin 4 → ℝ) (n : Fin 4 → ℤ) :
    dynSymbol φ P R (fun k => p k + (2 * Real.pi) * n k) = dynSymbol φ P R p := by
  have he (x : Site) : Complex.exp (Complex.I *
      (momentumDot (fun k => p k + (2 * Real.pi) * n k) x : ℂ)) =
      Complex.exp (Complex.I * (momentumDot p x : ℂ)) := by
    rw [momentumDot_add_period]
    have hh := exp_I_add_period (momentumDot p x : ℂ) (∑ k, n k * x k)
    push_cast at hh ⊢
    exact hh
  simp only [dynSymbol, dynSymbolInv, dynLaplaceIntegrand, Complex.exp_neg, he]

end Phi44.Proofs
