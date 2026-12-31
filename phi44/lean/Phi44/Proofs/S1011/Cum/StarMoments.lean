module

public import Phi44.Defs.S1011.Chains
import Phi44.Proofs.S1011.Chains.Star
import Mathlib.Tactic.Linarith

/-!
# Absolute moments of centered star observables

The centered form is used to integrate the covariance differences in
Lemma 11.7, paper line 3718.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Cum

theorem star_centered_absolute_integral {X : Type*} [Fintype X] [DecidableEq X]
    {F : (X → ℝ) → ℝ} {f : X → X → ℝ} (hf : IsStarBound F f)
    (μ : Measure (X → ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ x, (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂μ) ≤ ENNReal.ofReal C) :
    (∫⁻ φ, ENNReal.ofReal |F φ - F 0| ∂μ) ≤ ENNReal.ofReal (C * starSum f) := by
  let E (x : X) (φ : X → ℝ) := Real.exp (8 * |φ x|)
  have hp (x φ) : 0 ≤ E x φ := Real.exp_nonneg _
  have hE (x) : Measurable (E x) := by dsimp [E]; fun_prop
  have hi (x) : Integrable (E x) μ := by
    have ho := integrable_toReal_of_lintegral_ne_top (μ := μ)
      (ENNReal.measurable_ofReal.comp (hE x)).aemeasurable
      ((hM x).trans_lt ENNReal.ofReal_lt_top).ne
    have he : (fun φ => ((ENNReal.ofReal ∘ E x) φ).toReal) = E x :=
      funext fun φ => ENNReal.toReal_ofReal (hp x φ)
    rwa [he] at ho
  have hCe (x) : ∫ φ, E x φ ∂μ ≤ C := by
    have hh := hM x
    change (∫⁻ φ, ENNReal.ofReal (E x φ) ∂μ) ≤ _ at hh
    rw [← ofReal_integral_eq_lintegral_ofReal (hi x) (ae_of_all _ (hp x))] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hh
  let W (x z : X) (φ : X → ℝ) := f x z * ((E x φ + E z φ) / 2)
  have hW (x z) : Integrable (W x z) μ :=
    (((hi x).add (hi z)).div_const 2).const_mul _
  have hWW (x) : Integrable (fun φ => ∑ z, W x z φ) μ :=
    integrable_finsetSum _ (fun z _ => hW x z)
  have hSum : Integrable (fun φ => ∑ x, ∑ z, W x z φ) μ :=
    integrable_finsetSum _ (fun x _ => hWW x)
  have hbound (φ : X → ℝ) : |F φ - F 0| ≤ ∑ x, ∑ z, W x z φ := by
    refine (Phi44.Proofs.chains_star_sub_zero hf φ).trans (Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum fun z _ => ?_)
    apply mul_le_mul_of_nonneg_left _ (hf.2.1 _ _)
    have hx : |φ x| ≤ Real.exp (4 * |φ x|) := by
      linarith only [Real.add_one_le_exp (4 * |φ x|), abs_nonneg (φ x)]
    refine (mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)).trans ?_
    have hsq (u : X) : Real.exp (4 * |φ u|) ^ 2 = E u φ := by
      dsimp only [E]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    linarith only [sq_nonneg (Real.exp (4 * |φ x|) - Real.exp (4 * |φ z|)), hsq x, hsq z]
  have hpos (φ : X → ℝ) : 0 ≤ ∑ x, ∑ z, W x z φ :=
    (abs_nonneg _).trans (hbound φ)
  refine (lintegral_mono fun φ => ENNReal.ofReal_le_ofReal (hbound φ)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hSum (ae_of_all _ hpos)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_finsetSum _ (fun x _ => hWW x)]
  unfold starSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ (fun z _ => hW x z), Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [show (∫ φ, W x z φ ∂μ) =
      f x z * (((∫ φ, E x φ ∂μ) + ∫ φ, E z φ ∂μ) / 2) by
    unfold W
    rw [integral_const_mul, integral_div, integral_add (hi x) (hi z)]]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (by linarith only [hCe x, hCe z]) (hf.2.1 x z)

end Phi44.Proofs.Cum
