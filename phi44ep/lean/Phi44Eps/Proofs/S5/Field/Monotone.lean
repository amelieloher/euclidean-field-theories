module

public import Phi44Eps.Statements.S5.FieldStatements
import Phi44Eps.Proofs.Foundations.FKG.Inequality
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative

/-!
# Monotone functions are positively correlated in every field

Paper `paper/phi44eps.tex`, line 917, Lemma 5.5(i). The weight `exp(½⟨φ,Jφ⟩ + ⟨h,φ⟩)` of a ferromagnet is log-supermodular for every field `h`, since the field is linear
and the diagonal of `J` contributes a sum of functions of one spin. So the inequality FKG on `ℝ^X` applies.

* `hasExpMoments_ferroLaw`: the laws of finite ferromagnets have all exponential moments;
* `ferroExponent_supermodular`: the exponent is supermodular;
* `arbitraryFieldMonotone`: the target.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

variable {X : Type*} [Fintype X]

/-- The law of a finite ferromagnet has all exponential moments, for every matrix and every field. -/
theorem hasExpMoments_ferroLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : HasExpMoments (ferroLaw g b J h) := by
  refine ⟨isProbabilityMeasure_ferroLaw hg b J h, fun s C => integrable_ferroLaw hg b J h (by fun_prop) ⟨|C| + 1, fun φ => ?_⟩⟩
  have hs : ∑ x ∈ s, |φ x| ≤ ∑ x, |φ x| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun x _ _ => abs_nonneg _
  have h0 : 0 ≤ ∑ x ∈ s, |φ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  rw [Real.abs_exp]
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg C]))
  calc C * ∑ x ∈ s, |φ x| ≤ |C| * ∑ x ∈ s, |φ x| := mul_le_mul_of_nonneg_right (le_abs_self C) h0
    _ ≤ (|C| + 1) * ∑ x, |φ x| := mul_le_mul (by linarith) hs h0 (by positivity)

private theorem mul_add_mul_le_min_max (a b c d : ℝ) : a * b + c * d ≤ min a c * min b d + max a c * max b d := by
  rcases le_total a c with h | h <;> rcases le_total b d with h' | h' <;> simp only [h, h', min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]

/-- The exponent of a ferromagnet is supermodular, for a field of any sign and any diagonal of `J`. -/
theorem ferroExponent_supermodular {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h φ ψ : X → ℝ) :
    ferroExponent J h φ + ferroExponent J h ψ ≤ ferroExponent J h (φ ⊓ ψ) + ferroExponent J h (φ ⊔ ψ) := by
  have h1 : (∑ x, h x * φ x) + ∑ x, h x * ψ x = (∑ x, h x * (φ ⊓ ψ) x) + ∑ x, h x * (φ ⊔ ψ) x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.inf_apply, Pi.sup_apply, ← mul_add, ← mul_add, inf_add_sup]
  have h2 : (∑ x, ∑ y, J x y * φ x * φ y) + ∑ x, ∑ y, J x y * ψ x * ψ y ≤
      (∑ x, ∑ y, J x y * (φ ⊓ ψ) x * (φ ⊓ ψ) y) + ∑ x, ∑ y, J x y * (φ ⊔ ψ) x * (φ ⊔ ψ) y := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    simp only [mul_assoc, ← mul_add, Pi.inf_apply, Pi.sup_apply]
    by_cases hxy : x = y
    · subst hxy
      refine le_of_eq (congrArg _ ?_)
      rcases le_total (φ x) (ψ x) with h' | h' <;> simp [h', add_comm]
    · exact mul_le_mul_of_nonneg_left (mul_add_mul_le_min_max _ _ _ _) (hJ.2 x y hxy)
  unfold ferroExponent
  linarith

/-- Integrability under the law gives integrability of the product with the weight under the reference measure. -/
private theorem integrable_mul_exp_of_ferroLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) {F : (X → ℝ) → ℝ}
    (hF : Integrable F (ferroLaw g b J h)) : Integrable (fun φ => F φ * Real.exp (ferroExponent J h φ)) (ferroRef g b X) := by
  rw [ferroLaw, integrable_smul_measure (ENNReal.inv_ne_zero.mpr (ferroPartition_lt_top hg b J h).ne)
    (ENNReal.inv_ne_top.mpr (ferroPartition_pos hg b J h).ne'), ferroMeasure_eq,
    integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at hF
  refine hF.congr (ae_of_all _ fun φ => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

/-- **Lemma 5.5(i)**: the inequality FKG for a finite ferromagnet in an arbitrary field. -/
theorem arbitraryFieldMonotone : Phi44Eps.ArbitraryField.partMonotone.Stmt := by
  intro X _ g b J h hgb hJ
  have hg := hgb.1
  refine ⟨hasExpMoments_ferroLaw hg b J h, fun s F₁ F₂ _ _ hc₁ hc₂ hm₁ hm₂ hL₁ hL₂ => ?_⟩
  have := isProbabilityMeasure_ferroLaw hg b J h
  have key := productFKG X (fun _ => singleSpin g b) (fun φ => Real.exp (ferroExponent J h φ)) F₁ F₂
    (continuous_ferroExponent J h).rexp.measurable (fun φ => (Real.exp_pos _).le)
    (fun φ ψ => by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (ferroExponent_supermodular hJ h φ ψ))
    hc₁.measurable hc₂.measurable hm₁ hm₂ (integrable_exp_ferroExponent hg b J h)
    (integrable_mul_exp_of_ferroLaw hg b J h (hL₁.integrable one_le_two))
    (integrable_mul_exp_of_ferroLaw hg b J h (hL₂.integrable one_le_two))
    (integrable_mul_exp_of_ferroLaw hg b J h (hL₁.integrable_mul hL₂))
  have hZ := integral_exp_ferroExponent_pos hg b J h
  rw [covariance_eq_sub hL₁ hL₂]
  simp only [Pi.mul_apply]
  rw [integral_ferroLaw hg, integral_ferroLaw hg, integral_ferroLaw hg, div_mul_div_comm, sub_nonneg, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  have := mul_le_mul_of_nonneg_right key hZ.le
  unfold ferroRef
  unfold ferroRef at this
  linarith

end Phi44Eps.Proofs
