module

public import SigmaModel.Proofs.Lift.FlatCost.PolynomialNorm
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Weighted polynomial differentiation (L4032–L4042)

Coefficient bounds for the directional derivative of the quartic action.
-/

public section

namespace SigmaModel.LiftSource

open MvPolynomial

private theorem derivative_monomial_weight {I : Type*}
    (w : I → ℝ) (a : I →₀ ℕ) (c : ℝ) (i : I) :
    w i * liftPolyNorm w (pderiv i (monomial a c)) =
      (a i : ℝ) * (|c| * a.prod (fun j m => w j ^ m)) := by
  classical
  rw [pderiv_monomial, LiftFlat.polyNorm_monomial]
  by_cases hi : a i = 0
  · simp [hi]
  have hprod : (a - Finsupp.single i 1).prod (fun j m => w j ^ m) * w i =
      a.prod (fun j m => w j ^ m) := by
    conv_lhs => rw [← show (Finsupp.single i 1).prod (fun j m => w j ^ m) = w i by
      simp [Finsupp.prod_single_index]]
    rw [← Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..),
      Finsupp.sub_add_single_one_cancel hi]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (a i) : (0 : ℝ) ≤ a i), ← hprod]
  ring

/-- A weighted sum of all first coefficient derivatives costs at most the degree. -/
theorem polyNorm_pderiv_sum {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (p : MvPolynomial I ℝ) :
    ∑ i, w i * liftPolyNorm w (pderiv i p) ≤ (p.totalDegree : ℝ) * liftPolyNorm w p := by
  classical
  have h (i : I) : w i * liftPolyNorm w (pderiv i p) ≤
      ∑ a ∈ p.support, w i * liftPolyNorm w (pderiv i (monomial a (p.coeff a))) := by
    conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (LiftFlat.polyNorm_sum w hw _ _) (hw i)
  calc
    _ ≤ ∑ i : I, ∑ a ∈ p.support,
        w i * liftPolyNorm w (pderiv i (monomial a (p.coeff a))) :=
      Finset.sum_le_sum fun i _ => h i
    _ = ∑ a ∈ p.support, (∑ i : I, (a i : ℝ)) *
        (|p.coeff a| * a.prod (fun j m => w j ^ m)) := by
      rw [Finset.sum_comm]
      simp only [derivative_monomial_weight w, Finset.sum_mul]
    _ ≤ _ := by
      unfold liftPolyNorm
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg (hw j) _))
      have hsum : ∑ i : I, a i ≤ p.totalDegree := by
        rw [← Finsupp.sum_fintype a (fun _ m => m) (fun _ => rfl)]
        exact le_totalDegree ha
      exact_mod_cast hsum

/-- A nonzero first derivative has degree strictly smaller than the original polynomial. -/
theorem pderiv_degree_succ {I : Type*} (p : MvPolynomial I ℝ) (i : I)
    (hp : pderiv i p ≠ 0) : (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  have hsupport : (pderiv i p).support.Nonempty := by
    simpa [Finset.nonempty_iff_ne_empty] using hp
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ hsupport (fun s => s.sum fun _ e => e)
  have hm' : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have hdeg := le_totalDegree hm'
  change (pderiv i p).support.sup (fun s => s.sum fun _ e => e) + 1 ≤ p.totalDegree
  rw [he]
  rw [Finsupp.sum_add_index' (h := fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hdeg
  exact hdeg

/-- Enlarging every argument weight by a factor costs at most that factor to the degree. -/
theorem polyNorm_scaleWeight {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (t : ℝ) (ht : 1 ≤ t) (p : MvPolynomial I ℝ) (d : ℕ)
    (hd : p.totalDegree ≤ d) :
    liftPolyNorm (fun i => t * w i) p ≤ t ^ d * liftPolyNorm w p := by
  classical
  unfold liftPolyNorm Finsupp.prod
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  have he : ∑ i ∈ a.support, a i ≤ d := (le_totalDegree ha).trans hd
  calc
    _ = t ^ (∑ i ∈ a.support, a i) * (|p.coeff a| *
        ∏ i ∈ a.support, w i ^ a i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht he)
      (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _))

/-- The coefficient norm of a polynomial directional derivative is bounded using
the weighted coefficient norms of the direction. -/
theorem polyNorm_direction {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : MvPolynomial I ℝ) (v : I → MvPolynomial I ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ i, liftPolyNorm w (v i) ≤ B * w i) :
    liftPolyNorm w (∑ i, v i * pderiv i p) ≤
      B * (p.totalDegree : ℝ) * liftPolyNorm w p := by
  classical
  calc
    _ ≤ ∑ i, liftPolyNorm w (v i * pderiv i p) := LiftFlat.polyNorm_sum w hw _ _
    _ ≤ ∑ i, B * (w i * liftPolyNorm w (pderiv i p)) := by
      refine Finset.sum_le_sum fun i _ => (LiftFlat.polyNorm_mul w hw _ _).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hv i) (LiftFlat.polyNorm_nonneg w hw _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (polyNorm_pderiv_sum w hw p) hB

/-- Differentiating along polynomial coefficients of degree at most k increases
the original degree by at most k - 1, when the original degree is positive. -/
theorem degree_direction {I : Type*} [Fintype I] (p : MvPolynomial I ℝ)
    (v : I → MvPolynomial I ℝ) (d k : ℕ) (hd₀ : 0 < d) (hd : p.totalDegree ≤ d)
    (hv : ∀ i, (v i).totalDegree ≤ k) :
    (∑ i, v i * pderiv i p).totalDegree ≤ k + (d - 1) := by
  classical
  apply totalDegree_finsetSum_le
  intro i _
  by_cases h : pderiv i p = 0
  · simp [h]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hv i) (by
    have := (pderiv_degree_succ p i h).trans hd
    omega))

private theorem polyNorm_prod {I J : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S : Finset J) (p : J → MvPolynomial I ℝ) :
    liftPolyNorm w (∏ i ∈ S, p i) ≤ ∏ i ∈ S, liftPolyNorm w (p i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [← C_1, LiftFlat.polyNorm_C, abs_one]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (LiftFlat.polyNorm_mul w hw _ _).trans
      (mul_le_mul_of_nonneg_left ih (LiftFlat.polyNorm_nonneg w hw _))

private theorem polyNorm_pow {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : MvPolynomial I ℝ) (k : ℕ) :
    liftPolyNorm w (p ^ k) ≤ liftPolyNorm w p ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    rw [← C_1, LiftFlat.polyNorm_C, abs_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (LiftFlat.polyNorm_mul w hw _ _).trans
      (mul_le_mul_of_nonneg_right ih (LiftFlat.polyNorm_nonneg w hw _))

/-- Evaluation into another polynomial ring is bounded by evaluation of the
absolute coefficients at the substituted coefficient norms. -/
theorem polyNorm_aeval {I J : Type*} (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (v : I → MvPolynomial J ℝ) (p : MvPolynomial I ℝ) :
    liftPolyNorm w (aeval v p) ≤ liftPolyNorm (fun i => liftPolyNorm w (v i)) p := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  refine (LiftFlat.polyNorm_sum w hw _ _).trans ?_
  unfold liftPolyNorm
  refine Finset.sum_le_sum fun a _ => ?_
  rw [aeval_monomial]
  change liftPolyNorm w (C (p.coeff a) * a.prod (fun i e => v i ^ e)) ≤ _
  refine (LiftFlat.polyNorm_C_mul_le w hw _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold Finsupp.prod
  exact (polyNorm_prod w hw _ _).trans
    (Finset.prod_le_prod₀ (fun i _ => LiftFlat.polyNorm_nonneg w hw _) fun i _ =>
      polyNorm_pow w hw (v i) _)

/-- Polynomial substitution of degree at most k multiplies the original degree by at most k. -/
theorem degree_aeval {I J : Type*} (v : I → MvPolynomial J ℝ) (p : MvPolynomial I ℝ)
    (k : ℕ) (hv : ∀ i, (v i).totalDegree ≤ k) :
    (aeval v p).totalDegree ≤ p.totalDegree * k := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [aeval_monomial]
  change (C (p.coeff a) * a.prod (fun i e => v i ^ e)).totalDegree ≤ _
  refine (LiftFlat.degree_C_mul_le _ _).trans ?_
  unfold Finsupp.prod
  calc
    _ ≤ ∑ i ∈ a.support, (v i ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i * k := by
      refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
      exact Nat.mul_le_mul_left _ (hv i)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (le_totalDegree ha)

/-- If direction coefficients decay from a distant source, a smaller argument weight can
be used after differentiation while the larger weight still pays for the differentiated leg. -/
theorem polyNorm_direction_twoWeights {I : Type*} [Fintype I]
    (w W : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : ∀ i, w i ≤ W i)
    (p : MvPolynomial I ℝ) (v : I → MvPolynomial I ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ i, liftPolyNorm w (v i) ≤ B * W i) :
    liftPolyNorm w (∑ i, v i * pderiv i p) ≤
      B * (p.totalDegree : ℝ) * liftPolyNorm W p := by
  classical
  have hW₀ (i : I) := (hw i).trans (hW i)
  calc
    _ ≤ ∑ i, liftPolyNorm w (v i * pderiv i p) := LiftFlat.polyNorm_sum w hw _ _
    _ ≤ ∑ i, B * (W i * liftPolyNorm W (pderiv i p)) := by
      refine Finset.sum_le_sum fun i _ => (LiftFlat.polyNorm_mul w hw _ _).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul (hv i) (LiftFlat.polyNorm_mono hw hW _)
        (LiftFlat.polyNorm_nonneg w hw _) (mul_nonneg hB (hW₀ i))
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (polyNorm_pderiv_sum W hW₀ p) hB

end SigmaModel.LiftSource
