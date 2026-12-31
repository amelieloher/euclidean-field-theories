module

public import YMFlow.M2.Proofs.GaussAverage.AvgCore

/-!
# l.gaussaverage, helper: the size of the averaged derivative (09:34)

The double sum `Σ_{(i,e')} Π_r J(e'_r, e_r) E[∂𝓡_i(A+Z)(e')]` is summed first over the terms, inside the
expectation (`integral_tsum`), and its size is at most `Σ_{e'} Π_r |J(e'_r,e_r)| E[|∂𝓡(A+Z)(e')|]`.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ} {ι : Type} [Countable ι] {r : ι → Field ℤ (Lie N) → ℝ} {c₀ C₀ β : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Field ℤ (Lie N)}

/-- **The double sums converge absolutely.** -/
theorem avg_summable (hev : EveryFieldFam c₀ C₀ β r)
    (hmeas : ∀ i {l : ℕ}, l ≤ 3 → ∀ (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      Measurable fun B => dirDeriv (r i) B es Xs)
    (hZ : Measurable Z) (A : Field ℤ (Lie N)) {J : Link ℤ → Link ℤ → ℝ} {M0 : ℝ}
    (hJ : ∀ f, ∑' e, ENNReal.ofReal |J e f| ≤ ENNReal.ofReal M0) {j : ℕ} (hj : j < 3)
    (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N) :
    Summable fun p : ι × (Fin (j + 1) → Link ℤ) =>
      |(∏ k, J (p.2 k) (es k)) * ∫ ω, dirDeriv (r p.1) (A + Z ω) p.2 Xs ∂P| := by
  refine (avg_abs_summable (P := P) hev hmeas hZ A hJ hj es Xs).of_nonneg_of_le (fun p => abs_nonneg _)
    fun p => ?_
  rw [← integral_const_mul]
  exact abs_integral_le_integral_abs

/-- **The size of the averaged derivative.** -/
theorem avg_enorm_le (hC₀ : 0 ≤ C₀) (hβ : 0 ≤ β) (hev : EveryFieldFam c₀ C₀ β r)
    (hmeas : ∀ i {l : ℕ}, l ≤ 3 → ∀ (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      Measurable fun B => dirDeriv (r i) B es Xs)
    (hZ : Measurable Z) (A : Field ℤ (Lie N)) {J : Link ℤ → Link ℤ → ℝ} {M0 : ℝ}
    (hJ : ∀ f, ∑' e, ENNReal.ofReal |J e f| ≤ ENNReal.ofReal M0) {j : ℕ} (hj : j < 3)
    (E : Fin (j + 1) → Link ℤ) (as : Fin (j + 1) → LieIdx N) :
    ‖∑' p : ι × (Fin (j + 1) → Link ℤ), (∏ k, J (p.2 k) (E k)) *
        ∫ ω, dirDeriv (r p.1) (A + Z ω) p.2 (fun k => lieBasis N (as k)) ∂P‖ₑ ≤
      ∑' e' : Fin (j + 1) → Link ℤ, (∏ k, ENNReal.ofReal |J (e' k) (E k)|) *
        ∫⁻ ω, coordDerivMax (fun Ys => ∑' i, dirDeriv (r i) (A + Z ω) e' Ys) ∂P := by
  set Xs : Fin (j + 1) → Lie N := fun k => lieBasis N (as k)
  set T : ι × (Fin (j + 1) → Link ℤ) → ℝ := fun p =>
    (∏ k, J (p.2 k) (E k)) * ∫ ω, dirDeriv (r p.1) (A + Z ω) p.2 Xs ∂P
  have hs : Summable T := (avg_summable (P := P) hev hmeas hZ A hJ hj E Xs).of_abs
  have h1 : ∑' p, T p = ∑' e' : Fin (j + 1) → Link ℤ, ∑' i : ι, T (i, e') := by
    rw [hs.tsum_prod]
    exact (hs.tsum_comm (f := fun i e' => T (i, e'))).symm
  have h2 : ∀ e' : Fin (j + 1) → Link ℤ, ∑' i : ι, T (i, e') =
      (∏ k, J (e' k) (E k)) * ∫ ω, ∑' i, dirDeriv (r i) (A + Z ω) e' Xs ∂P := by
    intro e'
    simp only [T]
    rw [tsum_mul_left, integral_tsum
      (fun i => (d_integrable (P := P) hC₀ hβ hev hmeas hZ A hj i e' Xs).aestronglyMeasurable)
      (lint_tsum_ne_top (P := P) hev hmeas hZ A hj e' Xs)]
  rw [h1]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun e' => ?_)
  rw [h2 e', enorm_mul, enorm_prod_eq]
  refine mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ω => ?_)) _
  exact le_iSup (fun as' : Fin (j + 1) → LieIdx N => (‖∑' i, dirDeriv (r i) (A + Z ω) e'
    (fun k => lieBasis N (as' k))‖₊ : ℝ≥0∞)) as

end YMFlow.M2.Proofs.GaussAverage
