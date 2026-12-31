module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The mean-value bound for a continuous path with finitely many joins (L6114–L6117). -/

public section

open Set

namespace SigmaModel.ScreenGridRotation

/-- A derivative bound away from finitely many points controls the entire increment. -/
theorem abs_sub_le_of_piecewise_deriv {f : ℝ → ℝ} {C : ℝ} (breaks : Finset ℝ)
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ breaks → DifferentiableAt ℝ f x ∧ |deriv f x| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  classical
  induction breaks using Finset.induction_on generalizing a b with
  | empty =>
    rcases hab.eq_or_lt with rfl | hab
    · simp
    obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope f hab hf
      (fun x hx => (hd x hx (by simp)).1.differentiableWithinAt)
    have h := (hd x hx (by simp)).2
    rw [he, abs_div, abs_of_pos (sub_pos.mpr hab)] at h
    exact (div_le_iff₀ (sub_pos.mpr hab)).mp h
  | @insert c breaks hc ih =>
    by_cases h : c ∈ Ioo a b
    · have h₁ := ih h.1.le (hf.mono (Icc_subset_Icc_right h.2.le))
        (fun x hx hx' => hd x ⟨hx.1, hx.2.trans h.2⟩
          (by simp [hx', ne_of_lt hx.2]))
      have h₂ := ih h.2.le (hf.mono (Icc_subset_Icc_left h.1.le))
        (fun x hx hx' => hd x ⟨h.1.trans hx.1, hx.2⟩
          (by simp [hx', ne_of_gt hx.1]))
      calc
        |f b - f a| = |(f b - f c) + (f c - f a)| := by ring_nf
        _ ≤ |f b - f c| + |f c - f a| := abs_add_le ..
        _ ≤ C * (b - c) + C * (c - a) := add_le_add h₂ h₁
        _ = C * (b - a) := by ring
    · exact ih hab hf fun x hx hx' => hd x hx (by
        simp [hx', show x ≠ c from fun he => h (he ▸ hx)])

/-- The real Cauchy–Schwarz inequality for two continuous tests on a compact space. -/
theorem abs_integral_mul_le_sqrt {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  open MeasureTheory in
  have hfm := hf.memLp_of_hasCompactSupport (μ := μ) (p := 2)
    (HasCompactSupport.of_compactSpace f)
  open MeasureTheory in
  have hgm := hg.memLp_of_hasCompactSupport (μ := μ) (p := 2)
    (HasCompactSupport.of_compactSpace g)
  open MeasureTheory in
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun x => |f x|) (g := fun x => |g x|)
    (.of_forall fun _ => abs_nonneg _) (.of_forall fun _ => abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using hfm.norm)
    (by simpa [Real.norm_eq_abs] using hgm.norm)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  open MeasureTheory in
  exact (abs_integral_le_integral_abs (f := fun x => f x * g x)).trans
    (by simpa only [abs_mul] using h)

end SigmaModel.ScreenGridRotation
