module

public import SigmaModel.Defs.Stiff.Expansion
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.WeightedPolynomial
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Polynomial coefficient estimates for GaussianMoments (P2:L2717–2724). -/

public section

namespace SigmaModel.GaussianMoments

open Finset MvPolynomial Stiff

variable {ι : Type}

private theorem coefficientSum_eq (P : MvPolynomial ι ℝ) :
    coefficientSum P = Bg.Homotopy.coefficientSum (fun _ => 1) P := by
  simp [coefficientSum, Bg.Homotopy.coefficientSum, Bg.Homotopy.coefficientWeight,
    Finsupp.prod]

theorem coefficientSum_nonneg (P : MvPolynomial ι ℝ) : 0 ≤ coefficientSum P :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem coefficientSum_monomial (m : ι →₀ ℕ) (c : ℝ) :
    coefficientSum (monomial m c) = |c| := by
  classical
  by_cases h : c = 0
  · simp [h, coefficientSum]
  · simp [coefficientSum, support_monomial, h]

theorem coefficientSum_mul_le (P Q : MvPolynomial ι ℝ) :
    coefficientSum (P * Q) ≤ coefficientSum P * coefficientSum Q := by
  classical
  have he : P * Q =
      ∑ m ∈ P.support, ∑ n ∈ Q.support, monomial (m + n) (P.coeff m * Q.coeff n) := by
    exact MvPolynomial.mul_def
  rw [he, coefficientSum_eq]
  refine (Bg.Homotopy.coefficientSum_sum_le (fun _ => zero_le_one) _ _).trans ?_
  refine (sum_le_sum fun m _ =>
    Bg.Homotopy.coefficientSum_sum_le (fun _ => zero_le_one) _ _).trans_eq ?_
  simp_rw [← coefficientSum_eq, coefficientSum_monomial, abs_mul, ← mul_sum]
  exact sum_mul _ _ _ |>.symm

/-- A bound on unit monomials yields the same bound times the sum of absolute coefficients. -/
theorem linear_le_of_monomial (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (d : ℕ) (K : ℝ)
    (h : ∀ m : ι →₀ ℕ, m.sum (fun _ n => n) ≤ d → |L (monomial m 1)| ≤ K)
    (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ d) :
    |L P| ≤ coefficientSum P * K := by
  classical
  have he : L P = ∑ m ∈ P.support, P.coeff m * L (monomial m 1) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum]
    apply sum_congr rfl
    intro m _
    rw [← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [he, coefficientSum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ ((le_totalDegree hm).trans hP)) (abs_nonneg _)

/-- A positive-degree monomial is a coordinate times a monomial of degree one less. -/
theorem split_monomial [DecidableEq ι] {m : ι →₀ ℕ} (hm : m ≠ 0) :
    ∃ i n, m = n + Finsupp.single i 1 ∧
      m.sum (fun _ e => e) = n.sum (fun _ e => e) + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (Finsupp.ext h)
  have hs : Finsupp.single i 1 ≤ m := by
    intro j
    by_cases h : i = j
    · subst j
      simpa using Nat.one_le_iff_ne_zero.mpr hi
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
  refine ⟨i, m - Finsupp.single i 1, (tsub_add_cancel_of_le hs).symm, ?_⟩
  conv_lhs => rw [← tsub_add_cancel_of_le hs]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

/-- A partial derivative cannot increase total degree. -/
theorem totalDegree_pderiv_le [DecidableEq ι] (i : ι) (P : MvPolynomial ι ℝ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have hc : P.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro hz
    exact (mem_support_iff.mp hm) (by simp [coeff_pderiv, hz])
  have hd := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hd
  simp at hd
  omega

end SigmaModel.GaussianMoments
