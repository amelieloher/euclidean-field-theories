module

public import SigmaModel.Statements.Lift.FlatParts

/-!
# Weighted coefficient bounds for LiftFlatCost and LiftFlatPoly (L3892–L3896, L1063–L1072)
-/

public section

namespace SigmaModel.LiftFlat

open MvPolynomial

theorem polyNorm_monomial {I : Type*} (w : I → ℝ) (m : I →₀ ℕ) (c : ℝ) :
    liftPolyNorm w (monomial m c) = |c| * m.prod (fun i e => w i ^ e) := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [liftPolyNorm]
  · simp [liftPolyNorm, support_monomial, hc]

theorem polyNorm_add {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p q : MvPolynomial I ℝ) :
    liftPolyNorm w (p + q) ≤ liftPolyNorm w p + liftPolyNorm w q := by
  classical
  let S := p.support ∪ q.support
  have hs (v : MvPolynomial I ℝ) (h : v.support ⊆ S) :
      liftPolyNorm w v = ∑ a ∈ S, |v.coeff a| * a.prod (fun i e => w i ^ e) := by
    unfold liftPolyNorm
    exact Finset.sum_subset h fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.mp ha, abs_zero, zero_mul]
  rw [hs _ MvPolynomial.support_add, hs p Finset.subset_union_left,
    hs q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (p + q).coeff a = p.coeff a + q.coeff a from rfl, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _)

theorem polyNorm_sum {I J : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S : Finset J) (p : J → MvPolynomial I ℝ) :
    liftPolyNorm w (∑ i ∈ S, p i) ≤ ∑ i ∈ S, liftPolyNorm w (p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [liftPolyNorm]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (polyNorm_add w hw _ _).trans (add_le_add_right ih _)

theorem polyNorm_mul {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p q : MvPolynomial I ℝ) :
    liftPolyNorm w (p * q) ≤ liftPolyNorm w p * liftPolyNorm w q := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff, ← q.support_sum_monomial_coeff]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine (polyNorm_sum w hw _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => polyNorm_sum w hw _ _).trans_eq ?_
  simp only [monomial_mul_monomial, polyNorm_monomial, abs_mul]
  unfold liftPolyNorm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finsupp.prod_add_index (fun i _ => pow_zero (w i)) (fun i _ _ _ => pow_add (w i) _ _)]
  ring

theorem polyNorm_X {I : Type*} (w : I → ℝ) (i : I) : liftPolyNorm w (X i) = w i := by
  classical
  rw [X, polyNorm_monomial, Finsupp.prod_single_index (by simp)]
  simp

theorem polyNorm_C {I : Type*} (w : I → ℝ) (c : ℝ) : liftPolyNorm w (C c) = |c| := by
  change liftPolyNorm w (monomial 0 c) = _
  rw [polyNorm_monomial]
  simp

theorem polyNorm_rename {I J : Type*} (w : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : I → J) (p : MvPolynomial I ℝ) :
    liftPolyNorm w (rename f p) ≤ liftPolyNorm (w ∘ f) p := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  refine (polyNorm_sum w hw _ _).trans_eq ?_
  unfold liftPolyNorm
  refine Finset.sum_congr rfl fun a _ => ?_
  change liftPolyNorm w (rename f (monomial a (p.coeff a))) = _
  rw [rename_monomial, polyNorm_monomial,
    Finsupp.prod_mapDomain_index (fun i => pow_zero (w i)) (fun i _ _ => pow_add (w i) _ _)]
  rfl

theorem polyNorm_mono {I : Type*} {w w' : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hh : ∀ i, w i ≤ w' i) (p : MvPolynomial I ℝ) :
    liftPolyNorm w p ≤ liftPolyNorm w' p := by
  unfold liftPolyNorm Finsupp.prod
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hw i) _) fun i _ =>
      pow_le_pow_left₀ (hw i) (hh i) _) (abs_nonneg _)

theorem polyNorm_constWeight {I : Type*} (w : ℝ) (hw : 1 ≤ w)
    (p : MvPolynomial I ℝ) (d : ℕ) (hd : p.totalDegree ≤ d) :
    liftPolyNorm (fun _ => w) p ≤ liftPolyNorm (fun _ => 1) p * w ^ d := by
  classical
  unfold liftPolyNorm Finsupp.prod
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  simp only [one_pow, Finset.prod_const_one, mul_one]
  rw [Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw ?_) (abs_nonneg _)
  exact (le_totalDegree ha).trans hd

theorem degree_sum_le {I J : Type*} (S : Finset J) (p : J → MvPolynomial I ℝ)
    (d : ℕ) (h : ∀ i ∈ S, (p i).totalDegree ≤ d) :
    (∑ i ∈ S, p i).totalDegree ≤ d :=
  (totalDegree_finsetSum S p).trans (Finset.sup_le h)

theorem degree_C_mul_le {I : Type*} (a : ℝ) (p : MvPolynomial I ℝ) :
    (C a * p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_mul (C a) p

theorem polyNorm_C_mul_le {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : ℝ) (p : MvPolynomial I ℝ) :
    liftPolyNorm w (C c * p) ≤ |c| * liftPolyNorm w p := by
  simpa only [polyNorm_C] using polyNorm_mul w hw (C c) p

theorem polyNorm_sub {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p q : MvPolynomial I ℝ) :
    liftPolyNorm w (p - q) ≤ liftPolyNorm w p + liftPolyNorm w q := by
  rw [sub_eq_add_neg, ← neg_one_mul q, ← show C (-1 : ℝ) = (-1 : MvPolynomial I ℝ) by simp]
  exact (polyNorm_add w hw _ _).trans
    (by simpa using add_le_add_right (polyNorm_C_mul_le w hw (-1) q) (liftPolyNorm w p))

theorem polyNorm_nonneg {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (p : MvPolynomial I ℝ) :
    0 ≤ liftPolyNorm w p := by
  exact Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _)

end SigmaModel.LiftFlat
