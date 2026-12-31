module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Closure of the real subfield under the analytic operations in disk restoration
    (RestoredDiskReality, L6974–L7030). -/

public section

open MeasureTheory

namespace SigmaModel.DiskReality

theorem conj_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) :
    (starRingEnd ℂ) (∫ x, f x ∂μ) = ∫ x, (starRingEnd ℂ) (f x) ∂μ := by
  simpa only [Complex.conjCLE_apply] using
    (Complex.conjCLE.integral_comp_comm f (μ := μ)).symm

theorem conj_normedExp (z : ℂ) :
    (starRingEnd ℂ) (NormedSpace.exp z) = NormedSpace.exp ((starRingEnd ℂ) z) := by
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_conj]

theorem deriv_conj_fixed {f : ℝ → ℂ} (hf : ∀ t, (starRingEnd ℂ) (f t) = f t)
    (t : ℝ) : (starRingEnd ℂ) (deriv f t) = deriv f t := by
  by_cases hd : DifferentiableAt ℝ f t
  · have he : Complex.conjCLE ∘ f = f := by
      funext s
      exact hf s
    have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    change HasDerivAt (Complex.conjCLE ∘ f) ((starRingEnd ℂ) (deriv f t)) t at h
    rw [he] at h
    exact h.deriv.symm
  · simp [deriv_zero_of_not_differentiableAt hd]

theorem iteratedDeriv_conj_fixed {f : ℝ → ℂ} (hf : ∀ t, (starRingEnd ℂ) (f t) = f t)
    (j : ℕ) (t : ℝ) : (starRingEnd ℂ) (iteratedDeriv j f t) = iteratedDeriv j f t := by
  induction j generalizing t with
  | zero => simpa using hf t
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact deriv_conj_fixed ih t

end SigmaModel.DiskReality
