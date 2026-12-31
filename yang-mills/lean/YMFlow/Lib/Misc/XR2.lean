module

public import YMFlow.M456.Statements.Common
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# YMFlow.Lib.Misc.XR2

Library subject `Misc`: rules for the bounds `LpLe μ p f b` (`LpLe` of M4–M6), the same types in
several M4–M6 proofs, copied here unchanged except for their namespace. Source:

- `YMFlow.M456.Proofs.MovingMoments` (`Prob.lean`: `lpLe_of_le`, `lpLe_const_mul`, `lpLe_of_bound`, `lpLe_abs_integral_le`)
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.M456

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem lpLe_of_le {p : ℝ≥0∞} {f g : Ω → ℝ} {a : ℝ} (h : LpLe μ p g a)
    (hf : AEStronglyMeasurable f μ) (hfg : ∀ x, |f x| ≤ |g x|) : LpLe μ p f a :=
  ⟨hf, (eLpNorm_mono fun x => by simpa [Real.norm_eq_abs] using hfg x).trans h.2⟩

theorem lpLe_const_mul {p : ℝ≥0∞} {f : Ω → ℝ} {a : ℝ} (h : LpLe μ p f a) (c : ℝ) :
    LpLe μ p (fun x => c * f x) (|c| * a) := by
  refine ⟨h.1.const_mul c, ?_⟩
  have e : (fun x => c * f x) = c • f := rfl
  rw [e, eLpNorm_const_smul]
  have : ‖c‖ₑ = ENNReal.ofReal |c| := by rw [Real.enorm_eq_ofReal_abs]
  rw [this, ENNReal.ofReal_mul (abs_nonneg c)]
  exact mul_le_mul' le_rfl h.2

theorem lpLe_of_bound [IsProbabilityMeasure μ] {p : ℝ≥0∞} {f : Ω → ℝ} {c : ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x| ≤ c) : LpLe μ p f c := by
  refine ⟨hf, ?_⟩
  have := eLpNorm_le_of_ae_bound (p := p) (μ := μ) (f := f) (C := c)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)
  simpa [measure_univ] using this

theorem lpLe_abs_integral_le {f : Ω → ℝ} {a : ℝ} (h : LpLe μ 1 f a) (ha : 0 ≤ a) :
    |∫ x, f x ∂μ| ≤ a := by
  have h1 : ‖∫ x, f x ∂μ‖ₑ ≤ ENNReal.ofReal a := by
    refine (enorm_integral_le_lintegral_enorm f).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact h.2
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff ha] at h1
  exact h1

end YMFlow.Lib.Misc
