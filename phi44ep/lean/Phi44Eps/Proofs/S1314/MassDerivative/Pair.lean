module

public import Phi44Eps.Defs.Core.Ferromagnet
import Phi44Eps.Proofs.S1314.MassDerivative.OneSite
import Phi44Eps.Statements.Foundations.FndA.GeneralSpin
import Mathlib.MeasureTheory.Group.Prod

/-!
# Monomials in `φ₊(x)`, `φ₋(x)` at one site

Paper `paper/phi44eps.tex`, lines 4905–4913: "only even powers contribute". For two independent spins with the single-spin measure the integral of a monomial in the sum and the difference, times an even weight, is zero unless
both powers are even (`integral_odd`). So it is nonnegative (`pair_nonneg`), also with the factor `x² + y² - (1 + 1/200) q` if both powers are positive (`pair_site_nonneg`), by the inequality for one site.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.MassDerivative

private theorem measurePreserving_neg (g : ℝ≥0∞) (b : ℝ) : MeasurePreserving (fun x : ℝ => -x) (singleSpin g b) (singleSpin g b) :=
  ⟨measurable_neg, isEvenSpin_singleSpin (X := Unit) g b ()⟩

/-- If one of the powers is odd, the integral is zero. -/
private theorem integral_odd (g : ℝ≥0∞) (b : ℝ) {H : ℝ × ℝ → ℝ} (h1 : ∀ z, H z.swap = H z) (h2 : ∀ z, H (-z.1, -z.2) = H z) {m n : ℕ} (h : Odd m ∨ Odd n) :
    ∫ z : ℝ × ℝ, (z.1 + z.2) ^ m * (z.1 - z.2) ^ n * H z ∂(singleSpin g b).prod (singleSpin g b) = 0 := by
  have hs : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) ((singleSpin g b).prod (singleSpin g b)) ((singleSpin g b).prod (singleSpin g b)) := Measure.measurePreserving_swap
  have hn : MeasurePreserving ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)) ((singleSpin g b).prod (singleSpin g b)) ((singleSpin g b).prod (singleSpin g b)) :=
    (measurePreserving_neg g b).prod (measurePreserving_neg g b)
  have a1 := hs.integral_comp' fun z : ℝ × ℝ => (z.1 + z.2) ^ m * (z.1 - z.2) ^ n * H z
  have a2 := hn.integral_comp' fun z : ℝ × ℝ => (z.1 + z.2) ^ m * (z.1 - z.2) ^ n * H z
  rcases Nat.even_or_odd n with hn' | hn'
  · have hm : Odd m := h.resolve_right (Nat.not_odd_iff_even.2 hn')
    have e (z : ℝ × ℝ) : (-z.1 + -z.2) ^ m * (-z.1 - -z.2) ^ n * H (-z.1, -z.2) = -((z.1 + z.2) ^ m * (z.1 - z.2) ^ n * H z) := by
      rw [h2, show -z.1 + -z.2 = -(z.1 + z.2) by ring, show -z.1 - -z.2 = -(z.1 - z.2) by ring, hm.neg_pow, hn'.neg_pow]
      ring
    change ∫ z : ℝ × ℝ, (-z.1 + -z.2) ^ m * (-z.1 - -z.2) ^ n * H (-z.1, -z.2) ∂_ = _ at a2
    simp only [e, integral_neg] at a2
    linarith only [a2]
  · have e (z : ℝ × ℝ) : (z.2 + z.1) ^ m * (z.2 - z.1) ^ n * H z.swap = -((z.1 + z.2) ^ m * (z.1 - z.2) ^ n * H z) := by
      rw [h1, show z.2 + z.1 = z.1 + z.2 by ring, show z.2 - z.1 = -(z.1 - z.2) by ring, hn'.neg_pow]
      ring
    change ∫ z : ℝ × ℝ, (z.2 + z.1) ^ m * (z.2 - z.1) ^ n * H z.swap ∂_ = _ at a1
    simp only [e, integral_neg] at a1
    linarith only [a1]

/-- The integral of a monomial in the sum and the difference is nonnegative. -/
theorem pair_nonneg (g : ℝ≥0∞) (b a : ℝ) (m n : ℕ) :
    0 ≤ ∫ z : ℝ × ℝ, (z.1 + z.2) ^ m * (z.1 - z.2) ^ n * Real.exp (a / 2 * (z.1 ^ 2 + z.2 ^ 2)) ∂(singleSpin g b).prod (singleSpin g b) := by
  by_cases h : Odd m ∨ Odd n
  · rw [integral_odd g b (H := fun z => Real.exp (a / 2 * (z.1 ^ 2 + z.2 ^ 2))) (fun z => by simp [add_comm]) (fun z => by simp) h]
  · simp only [not_or, Nat.not_odd_iff_even] at h
    exact integral_nonneg fun z => mul_nonneg (mul_nonneg (h.1.pow_nonneg _) (h.2.pow_nonneg _)) (Real.exp_pos _).le

/-- With positive powers the mean of `x² + y²` is at least `(1 + 1/200) a/g`. -/
theorem pair_site_nonneg {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) {a : ℝ} (ha : 0 < a) (m n : ℕ) :
    0 ≤ ∫ z : ℝ × ℝ, (z.1 + z.2) ^ (m + 1) * (z.1 - z.2) ^ (n + 1) * ((z.1 ^ 2 + z.2 ^ 2 - 201 / 200 * (a / g.toReal)) * Real.exp (a / 2 * (z.1 ^ 2 + z.2 ^ 2)))
      ∂(singleSpin g b).prod (singleSpin g b) := by
  by_cases h : Odd (m + 1) ∨ Odd (n + 1)
  · rw [integral_odd g b (H := fun z => (z.1 ^ 2 + z.2 ^ 2 - 201 / 200 * (a / g.toReal)) * Real.exp (a / 2 * (z.1 ^ 2 + z.2 ^ 2))) (fun z => by simp [add_comm]) (fun z => by simp) h]
  · simp only [not_or, Nat.not_odd_iff_even] at h
    obtain ⟨⟨i, hi⟩, j, hj⟩ := h
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hG : 0 < g.toReal := ENNReal.toReal_pos hg.ne' ht.ne
    have hq : 0 < a / g.toReal := div_pos ha hG
    rw [show m + 1 = 2 * (i + 1) by omega, show n + 1 = 2 * (j + 1) by omega]
    have e : (singleSpin g b).prod (singleSpin g b) =
        (volume : Measure (ℝ × ℝ)).withDensity fun z => ENNReal.ofReal (Real.exp (-(g.toReal / 4 * z.1 ^ 4)) * Real.exp (-(g.toReal / 4 * z.2 ^ 4))) := by
      rw [singleSpin, ite_eq_right ht.ne, prod_withDensity (by fun_prop) (by fun_prop), Measure.volume_eq_prod]
      simp only [ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [e, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    refine (oneSite_nonneg hG hq i j).trans_eq (integral_congr_ae (.of_forall fun z => ?_))
    have e2 : g.toReal * (a / g.toReal) / 2 = a / 2 := by rw [mul_div_cancel₀ _ hG.ne']
    simp only
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, e2, ← Real.exp_add,
      show a / 2 * (z.1 ^ 2 + z.2 ^ 2) - g.toReal / 4 * (z.1 ^ 4 + z.2 ^ 4) = (-(g.toReal / 4 * z.1 ^ 4) + -(g.toReal / 4 * z.2 ^ 4)) + a / 2 * (z.1 ^ 2 + z.2 ^ 2) by ring,
      Real.exp_add _ (a / 2 * _)]
    ring

end Phi44Eps.Proofs.MassDerivative
