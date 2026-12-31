module

public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import YMFlow.Lib.Misc.PF1

/-!
# The integral `∫_kbox (1 + a g)^{-3} ≤ C (ab)^{-2}` (x.linearsolution, step 6 of the notes)

For a continuous `g ≥ b‖k‖²` on `[-π,π]⁴`: `(1 + a g)^{-3} ≤ 8 (1 + √(ab)‖k‖)^{-6}`, and
`∫_{ℝ⁴} (1 + s‖k‖)^{-6} dk = s^{-4} I₀` (Haar scaling; `I₀ < ∞` since `6 > 4`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.LinearSolution

theorem I0_nonneg : 0 ≤ Lib.Misc.I0 := integral_nonneg fun k => by positivity

end YMFlow.M456.Proofs.LinearSolution
