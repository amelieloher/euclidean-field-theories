module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Converting a pointwise comparison and an exceptional-event bound to the square error
in `HistoryJetLocalisation`, P2:L2252–2257 and P2:L2269–2272. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open MeasureTheory Filter

theorem integral_sq_le_of_fourth_on_exception {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    (f : Ω → ℝ) {G L : ℝ} (_hG : 0 ≤ G) (hL : 0 < L)
    (h4 : Integrable (fun ω => f ω ^ 4) μ)
    (hgood : ∀ᵐ ω ∂μ, ω ∉ A → |f ω| ≤ G) :
    ∫ ω, f ω ^ 2 ∂μ ≤ G ^ 2 + L ^ 2 * μ.real A + (∫ ω, f ω ^ 4 ∂μ) / L ^ 2 := by
  classical
  have hmajor : Integrable
      (fun ω => G ^ 2 + A.indicator (fun _ => L ^ 2) ω + f ω ^ 4 / L ^ 2) μ :=
    ((integrable_const _).add ((integrable_const _).indicator hA)).add (h4.div_const _)
  have hle : ∀ᵐ ω ∂μ, f ω ^ 2 ≤ G ^ 2 + A.indicator (fun _ => L ^ 2) ω + f ω ^ 4 / L ^ 2 := by
    filter_upwards [hgood] with ω hω
    by_cases hb : ω ∈ A
    · rw [Set.indicator_of_mem hb]
      by_cases hsmall : |f ω| ≤ L
      · have hh := pow_le_pow_left₀ (abs_nonneg _) hsmall 2
        rw [sq_abs] at hh
        have hpos : 0 ≤ f ω ^ 4 / L ^ 2 := by positivity
        linarith [sq_nonneg G]
      · have hh := pow_le_pow_left₀ hL.le (le_of_not_ge hsmall) 2
        rw [sq_abs] at hh
        have he : f ω ^ 2 ≤ f ω ^ 4 / L ^ 2 := by
          apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
          nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (f ω))]
        linarith [sq_nonneg G, sq_nonneg L]
    · rw [Set.indicator_of_notMem hb]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hω hb) 2
      rw [sq_abs] at hh
      have hpos : 0 ≤ f ω ^ 4 / L ^ 2 := by positivity
      linarith
  have h := integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg (f ω)) hmajor hle
  have hiA : Integrable (A.indicator (fun _ => L ^ 2)) μ := (integrable_const _).indicator hA
  have hiG : Integrable (fun _ : Ω => G ^ 2) μ := integrable_const _
  have he : (∫ ω, G ^ 2 + A.indicator (fun _ => L ^ 2) ω + f ω ^ 4 / L ^ 2 ∂μ) =
      G ^ 2 + L ^ 2 * μ.real A + (∫ ω, f ω ^ 4 ∂μ) / L ^ 2 := by
    exact (integral_add (hiG.add hiA) (h4.div_const (L ^ 2))).trans (by
      change ((∫ ω, G ^ 2 + A.indicator (fun _ => L ^ 2) ω ∂μ) +
          ∫ ω, f ω ^ 4 / L ^ 2 ∂μ) = _
      rw [integral_add hiG hiA, integral_indicator hA, integral_const, integral_const,
        integral_div, measureReal_restrict_apply_univ]
      simp [measureReal_def, mul_comm])
  exact h.trans_eq he

end SigmaModel.HistoryJetLocalisation


