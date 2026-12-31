module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# `Lᵖ` norms of functions close to one
A general lemma used for `CalMeanNorm` (P2:L5097–5103).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalMeanNorm

/-- On a probability space, a function close to one in `Lᵖ` has `Lᵖ` norm close to one. -/
theorem abs_norm_sub_one_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : eLpNorm (fun x => f x - 1) p μ ≤ ENNReal.ofReal δ) :
    |(eLpNorm f p μ).toReal - 1| ≤ δ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have h1 : eLpNorm (fun _ : Ω => (1 : ℝ)) p μ = 1 := by
    rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero μ)]
    simp
  have hsub : AEStronglyMeasurable (fun x => f x - 1) μ := hf.sub aestronglyMeasurable_const
  have hup : eLpNorm f p μ ≤ ENNReal.ofReal (δ + 1) := by
    have e : f = (fun x => f x - 1) + fun _ => (1 : ℝ) := by
      funext x; simp
    conv_lhs => rw [e]
    refine (eLpNorm_add_le hp).trans ?_
    rw [h1, ENNReal.ofReal_add hδ zero_le_one, ENNReal.ofReal_one]
    exact add_le_add h le_rfl
  have htop : eLpNorm f p μ ≠ ⊤ := (hup.trans_lt ENNReal.ofReal_lt_top).ne
  have hlow : 1 ≤ eLpNorm f p μ + ENNReal.ofReal δ := by
    have e : (fun _ : Ω => (1 : ℝ)) = f - fun x => f x - 1 := by
      funext x; simp
    rw [← h1]
    conv_lhs => rw [e]
    exact (eLpNorm_sub_le hp).trans (add_le_add le_rfl h)
  have hu := ENNReal.toReal_le_of_le_ofReal (by linarith) hup
  have hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop, ENNReal.ofReal_ne_top⟩) hlow
  rw [ENNReal.toReal_add htop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ,
    ENNReal.toReal_one] at hl
  rw [abs_le]
  constructor <;> linarith

end SigmaModel.CalMeanNorm
