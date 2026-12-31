module

public import YMFlow.M2.Proofs.GaussAverage.Lattice
public import YMFlow.M2.Proofs.GaussAverage.Tail
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import YMFlow.Lib.Series.Series01

/-!
# l.gaussaverage, helper: the expectation of the terms at `JB + Z` (09:34)

For a family of terms with (e.everyfield) whose derivatives are measurable, a measurable random field `Z`
and a field `A`: the derivatives at `A + Z` are integrable, the integrals of their absolute values are
summable over the terms, and through a kernel `J` with summable columns the double sums over terms and
fine tuples converge absolutely; the size of `Σ_{i,e'} Π_r J(e'_r, e_r) E[∂𝓡_i(A+Z)(e')]` is at most
`Σ_{e'} Π_r |J(e'_r,e_r)| E[|∂𝓡(A+Z)(e')|]`, the sum over the terms inside the expectation.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ} {ι : Type} {r : ι → Field ℤ (Lie N) → ℝ} {c₀ C₀ β : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Field ℤ (Lie N)}

/-- One term is at most the sum over the terms. -/
theorem enorm_d_le (hev : EveryFieldFam c₀ C₀ β r) {j : ℕ} (hj : j < 6) (i : ι) (F : Field ℤ (Lie N))
    (E : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N) :
    ‖dirDeriv (r i) F E Xs‖ₑ ≤ ENNReal.ofReal (dirSize Xs ^ (j + 1) * Eb c₀ C₀ β 0) := by
  have h0 : 0 ≤ dirSize Xs := by have := one_le_dirSize Xs; linarith
  rw [ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.le_tsum (f := fun i => ‖dirDeriv (r i) F E Xs‖ₑ) i).trans (tsum_enorm_le hev hj F E Xs)

theorem d_integrable (hC₀ : 0 ≤ C₀) (hβ : 0 ≤ β) (hev : EveryFieldFam c₀ C₀ β r)
    (hmeas : ∀ i {l : ℕ}, l ≤ 3 → ∀ (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      Measurable fun B => dirDeriv (r i) B es Xs)
    (hZ : Measurable Z) (A : Field ℤ (Lie N)) {j : ℕ} (hj : j < 3) (i : ι) (E : Fin (j + 1) → Link ℤ)
    (Xs : Fin (j + 1) → Lie N) :
    Integrable (fun ω => dirDeriv (r i) (A + Z ω) E Xs) P := by
  have hm : Measurable fun ω => dirDeriv (r i) (A + Z ω) E Xs :=
    (hmeas i (by omega) E Xs).comp (measurable_const.add hZ)
  refine (integrable_const (dirSize Xs ^ (j + 1) * Eb c₀ C₀ β 0)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have h := enorm_d_le hev (by omega) i (A + Z ω) E Xs
  rw [← ofReal_norm] at h
  have h0 : 0 ≤ dirSize Xs := by have := one_le_dirSize Xs; linarith
  have hE := Eb_nonneg (c := c₀) hC₀ hβ 0
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

variable [Countable ι]

/-- The integrals of the sizes of the terms are summable. -/
theorem lint_tsum_le (hev : EveryFieldFam c₀ C₀ β r)
    (hmeas : ∀ i {l : ℕ}, l ≤ 3 → ∀ (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      Measurable fun B => dirDeriv (r i) B es Xs)
    (hZ : Measurable Z) (A : Field ℤ (Lie N)) {j : ℕ} (hj : j < 3) (E : Fin (j + 1) → Link ℤ)
    (Xs : Fin (j + 1) → Lie N) :
    ∑' i, ∫⁻ ω, ‖dirDeriv (r i) (A + Z ω) E Xs‖ₑ ∂P ≤
      ENNReal.ofReal (dirSize Xs ^ (j + 1)) * ENNReal.ofReal (Eb c₀ C₀ β 0) := by
  rw [← lintegral_tsum (f := fun i ω => ‖dirDeriv (r i) (A + Z ω) E Xs‖ₑ) fun i =>
    ((hmeas i (by omega) E Xs).comp (measurable_const.add hZ)).enorm.aemeasurable]
  refine (lintegral_mono fun ω => tsum_enorm_le hev (by omega) (A + Z ω) E Xs).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

theorem lint_tsum_ne_top (hev : EveryFieldFam c₀ C₀ β r)
    (hmeas : ∀ i {l : ℕ}, l ≤ 3 → ∀ (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      Measurable fun B => dirDeriv (r i) B es Xs)
    (hZ : Measurable Z) (A : Field ℤ (Lie N)) {j : ℕ} (hj : j < 3) (E : Fin (j + 1) → Link ℤ)
    (Xs : Fin (j + 1) → Lie N) :
    ∑' i, ∫⁻ ω, ‖dirDeriv (r i) (A + Z ω) E Xs‖ₑ ∂P ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (lint_tsum_le hev hmeas hZ A hj E Xs)

theorem enorm_prod_eq {l : ℕ} (x : Fin l → ℝ) : ‖∏ k, x k‖ₑ = ∏ k, ENNReal.ofReal |x k| := by
  rw [Real.enorm_eq_ofReal_abs, Finset.abs_prod,
    ENNReal.ofReal_prod_of_nonneg fun k _ => abs_nonneg _]

/-- **The integrals of the absolute values of the summands are summable.** -/
theorem avg_abs_summable (hev : EveryFieldFam c₀ C₀ β r)
    (hmeas : ∀ i {l : ℕ}, l ≤ 3 → ∀ (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      Measurable fun B => dirDeriv (r i) B es Xs)
    (hZ : Measurable Z) (A : Field ℤ (Lie N)) {J : Link ℤ → Link ℤ → ℝ} {M0 : ℝ}
    (hJ : ∀ f, ∑' e, ENNReal.ofReal |J e f| ≤ ENNReal.ofReal M0) {j : ℕ} (hj : j < 3)
    (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N) :
    Summable fun p : ι × (Fin (j + 1) → Link ℤ) =>
      ∫ ω, |(∏ k, J (p.2 k) (es k)) * dirDeriv (r p.1) (A + Z ω) p.2 Xs| ∂P := by
  have hm : ∀ (i : ι) (e' : Fin (j + 1) → Link ℤ),
      Measurable fun ω => dirDeriv (r i) (A + Z ω) e' Xs :=
    fun i e' => (hmeas i (by omega) e' Xs).comp (measurable_const.add hZ)
  have heq : ∀ p : ι × (Fin (j + 1) → Link ℤ),
      ∫ ω, |(∏ k, J (p.2 k) (es k)) * dirDeriv (r p.1) (A + Z ω) p.2 Xs| ∂P =
        (‖∏ k, J (p.2 k) (es k)‖ₑ * ∫⁻ ω, ‖dirDeriv (r p.1) (A + Z ω) p.2 Xs‖ₑ ∂P).toReal := by
    intro p
    simp_rw [← Real.norm_eq_abs]
    rw [integral_norm_eq_lintegral_enorm ((hm p.1 p.2).const_mul _).aestronglyMeasurable]
    congr 1
    simp_rw [enorm_mul]
    exact lintegral_const_mul' _ _ enorm_ne_top
  simp_rw [heq]
  refine ENNReal.summable_toReal ?_
  set K := ENNReal.ofReal (dirSize Xs ^ (j + 1)) * ENNReal.ofReal (Eb c₀ C₀ β 0)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (b := K * ENNReal.ofReal M0 ^ (j + 1))
    (ENNReal.mul_ne_top hK (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) ?_
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  calc ∑' (e' : Fin (j + 1) → Link ℤ) (i : ι), ‖∏ k, J (e' k) (es k)‖ₑ *
        ∫⁻ ω, ‖dirDeriv (r i) (A + Z ω) e' Xs‖ₑ ∂P
      = ∑' e' : Fin (j + 1) → Link ℤ, (∏ k, ENNReal.ofReal |J (e' k) (es k)|) *
          ∑' i, ∫⁻ ω, ‖dirDeriv (r i) (A + Z ω) e' Xs‖ₑ ∂P := by
        refine tsum_congr fun e' => ?_
        rw [ENNReal.tsum_mul_left, enorm_prod_eq]
    _ ≤ ∑' e' : Fin (j + 1) → Link ℤ, (∏ k, ENNReal.ofReal |J (e' k) (es k)|) * K :=
        ENNReal.tsum_le_tsum fun e' => mul_le_mul_right (lint_tsum_le hev hmeas hZ A hj e' Xs) _
    _ = K * ∏ k, ∑' f, ENNReal.ofReal |J f (es k)| := by
        rw [ENNReal.tsum_mul_right, mul_comm,
          Lib.Series.tsum_pi_prod (j + 1) (fun k f => ENNReal.ofReal |J f (es k)|)]
    _ ≤ K * ENNReal.ofReal M0 ^ (j + 1) := by
        refine mul_le_mul_right ?_ _
        calc ∏ k, ∑' f, ENNReal.ofReal |J f (es k)| ≤ ∏ _k : Fin (j + 1), ENNReal.ofReal M0 :=
              Finset.prod_le_prod' fun k _ => hJ (es k)
          _ = _ := by simp

end YMFlow.M2.Proofs.GaussAverage
