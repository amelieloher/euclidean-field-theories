module

public import YMFlow.M1.Defs.Fourier
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.Lib.Laplace.Laplace01

/-!
# Fubini along the direction `e_4` (Statement 4.18, Step 5)

A momentum is written `kpt y x = (y₀, y₁, y₂, x)`; the integrals over `[-π,π]⁴` and over `ℝ⁴` are iterated
integrals, first over `x`, then over `y` (`MeasurableEquiv.piFinSuccAbove`, `integral_prod_symm`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace YMFlow.M1.Maxwell

open YMFlow

/-- The bound by iterated integrals on `ℝ⁴`. -/
theorem norm_integral_univ_le (F : (Dir → ℝ) → ℂ) (hF : Integrable F) (B : (Fin 3 → ℝ) → ℝ)
    (hB : Integrable B) (hb : ∀ y, (∀ j, y j ≠ 0) → ‖∫ x, F (Lib.Laplace.kpt y x)‖ ≤ B y) :
    ‖∫ k, F k‖ ≤ ∫ y, B y := by
  rw [Lib.Laplace.integral_split_univ F hF]
  refine norm_integral_le_of_norm_le hB ?_
  have h0 : ∀ᵐ y : Fin 3 → ℝ, ∀ j, y j ≠ 0 := by
    rw [ae_all_iff]
    intro j
    exact Measure.ae_eval_ne (fun _ => volume) j 0
  filter_upwards [h0] with y hy
  exact hb y hy

/-- A product of integrable functions of the three coordinates is integrable on `ℝ³`. -/
theorem integrable_prod3 (f : ℝ → ℝ) (hf : Integrable f) :
    Integrable (fun y : Fin 3 → ℝ => ∏ j, f (y j)) := by
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun _ => f) fun _ => hf

end YMFlow.M1.Maxwell
