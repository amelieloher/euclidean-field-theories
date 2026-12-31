module

public import Mathlib.Probability.Moments.Variance

/-!
# A bound for the variance from the `L²` norm

The variance `Var X = (∫⁻ ‖X - E X‖ₑ²).toReal` of Mathlib is at most `M²` when
`‖X - E X‖₂ ≤ M`; no integrability is needed (`Var X = 0` if `X ∉ L²`, and then `‖X - E X‖₂ = ∞`).
Used in the proof of Proposition 9.25 to bound `A(2)` by Lemma 8.6.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Upper

theorem variance_le_sq_of_eLpNorm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (h : eLpNorm (fun ω => X ω - ∫ ω', X ω' ∂P) 2 P ≤ ENNReal.ofReal M) :
    variance X P ≤ M ^ 2 := by
  have hm : AEStronglyMeasurable (fun ω => X ω - ∫ ω', X ω' ∂P) P :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have h1 : evariance X P = eLpNorm (fun ω => X ω - ∫ ω', X ω' ∂P) 2 P ^ 2 := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) hm]
    have := lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := P)
      (f := fun ω => X ω - ∫ ω', X ω' ∂P) (q := 2) (by norm_num)
    simp only [evariance]
    rw [← ENNReal.rpow_natCast]
    simpa using this
  have h2 : evariance X P ≤ ENNReal.ofReal M ^ 2 := by
    rw [h1]; gcongr
  have h3 : evariance X P ≤ ENNReal.ofReal (M ^ 2) := by
    rwa [ENNReal.ofReal_pow hM]
  unfold variance
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3

end KPZ.Upper
