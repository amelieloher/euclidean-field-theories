module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Weighted coefficient sums for GaussianHomotopyDegree

The absolute sums of weighted coefficients used at L4026 and L4042.
-/

public section

open Finset MvPolynomial

namespace SigmaModel.Bg.Homotopy

variable {α : Type*}

@[expose] noncomputable def coefficientWeight (w : α → ℝ) (a : α →₀ ℕ) : ℝ :=
  a.prod fun i e => w i ^ e

@[expose] noncomputable def coefficientSum (w : α → ℝ) (p : MvPolynomial α ℝ) : ℝ :=
  ∑ a ∈ p.support, |p.coeff a| * coefficientWeight w a

theorem coefficientWeight_nonneg {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (a : α →₀ ℕ) :
    0 ≤ coefficientWeight w a :=
  prod_nonneg fun i _ => pow_nonneg (hw i) _

theorem coefficientSum_nonneg {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (p : MvPolynomial α ℝ) :
    0 ≤ coefficientSum w p :=
  sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (coefficientWeight_nonneg hw a)

@[simp] theorem coefficientSum_zero (w : α → ℝ) : coefficientSum w 0 = 0 := by
  simp [coefficientSum]

private theorem coefficientSum_eq_sum (w : α → ℝ) {p : MvPolynomial α ℝ}
    {s : Finset (α →₀ ℕ)} (hs : p.support ⊆ s) :
    coefficientSum w p = ∑ a ∈ s, |p.coeff a| * coefficientWeight w a :=
  sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem coefficientSum_add_le {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (p q : MvPolynomial α ℝ) :
    coefficientSum w (p + q) ≤ coefficientSum w p + coefficientSum w q := by
  classical
  rw [coefficientSum_eq_sum w (s := p.support ∪ q.support) support_add,
    coefficientSum_eq_sum w subset_union_left, coefficientSum_eq_sum w subset_union_right,
    ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  change |p.coeff a + q.coeff a| * coefficientWeight w a ≤ _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (coefficientWeight_nonneg hw a)

theorem coefficientSum_sum_le {β : Type*} {w : α → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : Finset β) (p : β → MvPolynomial α ℝ) :
    coefficientSum w (∑ i ∈ s, p i) ≤ ∑ i ∈ s, coefficientSum w (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (coefficientSum_add_le hw _ _).trans (add_le_add_right ih _)

theorem coefficientSum_C_mul (w : α → ℝ) (a : ℝ) (p : MvPolynomial α ℝ) :
    coefficientSum w (C a * p) = |a| * coefficientSum w p := by
  have hs : (C a * p).support ⊆ p.support := by
    intro e he
    contrapose! he
    rw [notMem_support_iff] at he ⊢
    simp [coeff_C_mul, he]
  rw [coefficientSum_eq_sum w hs, coefficientSum, mul_sum]
  exact sum_congr rfl fun e _ => by rw [coeff_C_mul, abs_mul, mul_assoc]

theorem coefficientSum_mul_X (w : α → ℝ) (p : MvPolynomial α ℝ) (i : α) :
    coefficientSum w (p * X i) = w i * coefficientSum w p := by
  classical
  rw [coefficientSum, support_mul_X, sum_map, coefficientSum, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  change |(p * X i).coeff (e + Finsupp.single i 1)| * coefficientWeight w
    (e + Finsupp.single i 1) = _
  rw [coeff_mul_X]
  rw [coefficientWeight, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..),
    show (Finsupp.single i (1 : ℕ)).prod (fun j n => w j ^ n) = w i from
      (Finsupp.prod_single_index (h := fun j n => w j ^ n) (pow_zero _)).trans (pow_one _),
    ← coefficientWeight]
  ac_rfl

theorem coefficientSum_C (w : α → ℝ) (a : ℝ) : coefficientSum w (C a) = |a| := by
  classical
  rw [coefficientSum_eq_sum w (p := C a) (s := {0}) (support_monomial_subset (s := 0))]
  simp [coefficientWeight]

theorem totalDegree_C_mul_le (a : ℝ) (p : MvPolynomial α ℝ) :
    (C a * p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_mul (C a) p

end SigmaModel.Bg.Homotopy
