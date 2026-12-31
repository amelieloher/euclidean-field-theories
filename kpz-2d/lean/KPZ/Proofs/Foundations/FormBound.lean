module

public import KPZ.Statements.Foundations.GeneralAnalysis
import KPZ.Proofs.Foundations.FormBound.Basic
import KPZ.Proofs.Foundations.FormBound.Lipschitz
import KPZ.Proofs.Foundations.FormBound.Mollify
import KPZ.Proofs.Foundations.FormBound.PotentialLimit

/-!
# The form bound controls the Feynman–Kac semigroup

The form estimate gives the operator bound at Step 3 of the proof of Lemma 8.4.
Shift the potential and the form constant to make both nonnegative.
For Lipschitz potentials, bound a free half step with the potential multiplier.
Use the estimate for both drift directions to bound the split step.
Compare the bridge kernel to the split step with an (o(s)) error in norm.
Iterate over short times using the kernel semigroup law.
Convolve general bounded potentials with smooth bumps of mass one.
The form constant is preserved because translations preserve both test integrals.
The kernel bound survives the almost-everywhere limit of the potentials.
Finally cancel the exact exponential factor of the initial shift.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations

open FormBound

public theorem feynmanKacFormBound : FeynmanKacFormBound.Stmt := by
  intro n V hV hbd Λ hform α t ht g hg
  obtain ⟨K, hK⟩ := hbd
  let c := max K (-Λ)
  let U (x : Fin n → Plane) := V x + c
  have hc : K ≤ c := le_max_left _ _
  have hΛ₀ : 0 ≤ Λ + c := by
    have hh : -Λ ≤ c := le_max_right _ _
    linarith only [hh]
  have hU₀ (x : Fin n → Plane) : 0 ≤ U x := by
    have hh := (neg_abs_le (V x)).trans'
      (neg_le_neg ((hK x).trans hc))
    dsimp only [U]
    linarith only [hh]
  have hU : Measurable U := hV.add_const c
  have hUc (x : Fin n → Plane) : |U x| ≤ K + c := by
    rw [abs_of_nonneg (hU₀ x)]
    exact add_le_add ((le_abs_self _).trans (hK x)) le_rfl
  have hUform (f : (Fin n → Plane) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
      (hs : HasCompactSupport f) :
      (∫ x, U x * f x ^ 2) ≤ (Λ + c) * (∫ x, f x ^ 2) +
        (∫ x, ∑ i, ∑ j : Fin 2,
          (fderiv ℝ f x (Pi.single i (EuclideanSpace.single j (1 : ℝ)))) ^ 2) / 2 := by
    have hi : Integrable (fun x => f x ^ 2) :=
      (hf.continuous.pow 2).integrable_of_hasCompactSupport (by rw [pow_two]; exact hs.mul_right)
    have hiV : Integrable (fun x => V x * f x ^ 2) := by
      refine (hi.const_mul K).mono' (hV.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
      exact ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x))]
        exact mul_le_mul_of_nonneg_right (hK x) (sq_nonneg _)
    change (∫ x, (V x + c) * f x ^ 2) ≤ _
    simp_rw [add_mul]
    rw [integral_add hiV (hi.const_mul c), integral_const_mul]
    linarith only [hform f hf hs]
  obtain ⟨W, hWL, hWK, hWlim, hWform⟩ :=
    exists_lipschitz_potentials hU hUc hU₀ hUform
  choose L hL using hWL
  have hWm (j : ℕ) : Measurable (W j) := (hL j).continuous.measurable
  have hb := bound_of_ae_potential_limit hWm hU (fun j x => (hWK j x).2) hWlim
    α ht hg (by positivity : ENNReal.ofReal (Real.exp (2 * (Λ + c) * t)) ≠ 0)
    (fun j => lipschitz_kernel_form_bound (hL j) (fun x => (hWK j x).2) (fun x => (hWK j x).1)
      hΛ₀ (hWform j) α ht hg)
  let p := ENNReal.ofReal (Real.exp (c * t))
  have hp₀ : p ≠ 0 := by dsimp [p]; positivity
  have hpfin : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hex : ENNReal.ofReal (Real.exp (2 * ((Λ + c) * t))) =
      p ^ 2 * ENNReal.ofReal (Real.exp (2 * Λ * t)) := by
    dsimp only [p]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    norm_num
    congr 2
    ring
  have hk (x y : Fin n → Plane) : feynmanKacKernel U α t x y = p * feynmanKacKernel V α t x y :=
    kernel_add_const hV hK c α t x y
  simp_rw [hk, mul_assoc, lintegral_const_mul' _ _ hpfin, mul_pow] at hb
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hpfin), hex, mul_assoc] at hb
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ hp₀) (ENNReal.pow_ne_top hpfin)).mp hb

end KPZ.Foundations
