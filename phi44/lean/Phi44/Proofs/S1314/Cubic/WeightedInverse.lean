module

public import Phi44.Defs.S7.Torus
import Phi44.Proofs.Foundations.Fnd.Ineq.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Weighted estimate for the reference resolvent

Conjugation by an exponential multiplier costs at most the row sums
of the symmetric hyperbolic-cosine error, as in line 4798.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem cubic_dotProduct_le {X : Type} [Fintype X] (f g : X → ℝ) :
    f ⬝ᵥ g ≤ Real.sqrt (∑ x, f x ^ 2) * Real.sqrt (∑ x, g x ^ 2) := by
  have he (f : X → ℝ) : ‖(WithLp.toLp 2 f : EuclideanSpace ℝ X)‖ =
      Real.sqrt (∑ x, f x ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 f : EuclideanSpace ℝ X)), EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hi := real_inner_le_norm (WithLp.toLp 2 f : EuclideanSpace ℝ X) (WithLp.toLp 2 g)
  rw [he, he] at hi
  exact (dotProduct_comm f g).le.trans hi

/-- If the exponential conjugation costs at most half the rate, the
weighted Euclidean norm of the solution is bounded by `2/u` times
the weighted Euclidean norm of the datum. -/
public theorem cubic_weighted_inverse_bound {X : Type} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) (hA : A.IsSymm) (hpos : ∀ f : X → ℝ, 0 ≤ f ⬝ᵥ (A *ᵥ f))
    (ψ : X → ℝ) {u : ℝ} (hu : 0 < u)
    (hrow : ∀ x, ∑ y, |A x y| * (Real.cosh (ψ x - ψ y) - 1) ≤ u / 2)
    (f z : X → ℝ) (hf : (A + u • 1) *ᵥ f = z) :
    Real.sqrt (∑ x, (Real.exp (ψ x) * f x) ^ 2) ≤
      (2 / u) * Real.sqrt (∑ x, (Real.exp (ψ x) * z x) ^ 2) := by
  let w (x : X) := Real.exp (ψ x) * f x
  let hz (x : X) := Real.exp (ψ x) * z x
  have hw (x : X) : Real.exp (-ψ x) * w x = f x := by
    rw [show Real.exp (-ψ x) * w x = (Real.exp (-ψ x) * Real.exp (ψ x)) * f x by dsimp [w]; ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hc := conjugationIdentity X A ψ w hA
  have hsum : -((u / 2) * ∑ x, w x ^ 2) ≤
      ∑ x, ∑ y, A x y * w x * w y * (Real.cosh (ψ x - ψ y) - 1) := by
    refine le_trans ?_ hc.2
    rw [neg_le_neg_iff, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      rw [mul_comm (u / 2)]
      exact mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _)
  have he : w ⬝ᵥ hz = (fun x => Real.exp (ψ x) * w x) ⬝ᵥ (A *ᵥ f) +
      u * ∑ x, w x ^ 2 := by
    unfold hz
    rw [← hf, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => by ring
    · exact Finset.sum_congr rfl fun x _ => by dsimp [w]; ring
  have hform := hc.1
  rw [show (fun x => Real.exp (-ψ x) * w x) = f from funext hw] at hform
  have hlow : (u / 2) * ∑ x, w x ^ 2 ≤ w ⬝ᵥ hz := by
    rw [he, hform]
    linarith only [hsum, hpos w]
  let V := Real.sqrt (∑ x, w x ^ 2)
  let Z := Real.sqrt (∑ x, hz x ^ 2)
  have hv : V ^ 2 = ∑ x, w x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hC : w ⬝ᵥ hz ≤ V * Z := cubic_dotProduct_le w hz
  have h : (u / 2) * V ^ 2 ≤ V * Z := by rw [hv]; exact hlow.trans hC
  change V ≤ (2 / u) * Z
  by_cases hV : 0 < V
  · have hh : (u / 2) * V ≤ Z := by
      apply le_of_mul_le_mul_right (a := V) _ hV
      nlinarith only [h]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hu).mpr
    linarith only [hh]
  · exact (not_lt.mp hV).trans (mul_nonneg (div_nonneg (by norm_num) hu.le) (Real.sqrt_nonneg _))

open Real in
private theorem cubic_cosh_le (x : ℝ) : cosh x - 1 ≤ x ^ 2 / 2 * exp |x| := by
  set t := |x| / 2
  have ht : 0 ≤ t := by positivity
  have hx : |x| = 2 * t := by simp [t]; ring
  have hc : cosh x = (exp (2 * t) + exp (-(2 * t))) / 2 := by
    rw [← cosh_abs, hx, cosh_eq]
  have hsq : cosh x - 1 = (exp t - exp (-t)) ^ 2 / 2 := by
    rw [hc]
    have h1 : exp (2 * t) = exp t ^ 2 := by rw [← exp_nat_mul]; ring_nf
    have h2 : exp (-(2 * t)) = exp (-t) ^ 2 := by rw [← exp_nat_mul]; ring_nf
    have h3 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    rw [h1, h2]; nlinarith [h3]
  have hdiff : 0 ≤ exp t - exp (-t) := by
    have := exp_le_exp.2 (by linarith : -t ≤ t); linarith
  have hup : exp t - exp (-t) ≤ 2 * t * exp t := by
    have h := add_one_le_exp (-(2 * t))
    have h3 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have h4 : exp (-(2 * t)) = exp (-t) * exp (-t) := by rw [← exp_add]; ring_nf
    have hpos := exp_pos t
    nlinarith [exp_pos (-t)]
  rw [hsq, hx]
  have : (exp t - exp (-t)) ^ 2 ≤ (2 * t * exp t) ^ 2 := pow_le_pow_left₀ hdiff hup 2
  have h5 : exp (2 * t) = exp t ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have hxx : x ^ 2 = (2 * t) ^ 2 := by rw [← sq_abs, hx]
  rw [hxx, h5]
  nlinarith [this]


/-- A quadratic exponential moment of the off-diagonal entries suffices
for the row bound in the weighted inverse estimate. -/
public theorem cubic_weighted_inverse_lipschitz {X : Type} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) (hA : A.IsSymm) (hpos : ∀ f : X → ℝ, 0 ≤ f ⬝ᵥ (A *ᵥ f))
    (ψ : X → ℝ) (d : X → X → ℝ) (hψ : ∀ x y, |ψ x - ψ y| ≤ d x y)
    {r t H u : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) (hu : 0 < u) (htH : t ^ 2 * H ≤ u)
    (hrow : ∀ x, ∑ y, |A x y| * (d x y ^ 2 * Real.exp (r * d x y)) ≤ H)
    (f z : X → ℝ) (hf : (A + u • 1) *ᵥ f = z) :
    Real.sqrt (∑ x, (Real.exp (t * ψ x) * f x) ^ 2) ≤
      (2 / u) * Real.sqrt (∑ x, (Real.exp (t * ψ x) * z x) ^ 2) := by
  refine cubic_weighted_inverse_bound A hA hpos (fun x => t * ψ x) hu ?_ f z hf
  intro x
  have he (y : X) :
      Real.cosh (t * ψ x - t * ψ y) - 1 ≤ (t ^ 2 / 2) * (d x y ^ 2 * Real.exp (r * d x y)) := by
    have hd : 0 ≤ d x y := (abs_nonneg _).trans (hψ x y)
    have hdiff : |t * ψ x - t * ψ y| ≤ t * d x y := by
      rw [← mul_sub, abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (hψ x y) ht
    calc
      _ ≤ (t * ψ x - t * ψ y) ^ 2 / 2 * Real.exp |t * ψ x - t * ψ y| := cubic_cosh_le _
      _ ≤ (t * d x y) ^ 2 / 2 * Real.exp (r * d x y) := by
        apply mul_le_mul
        · rw [← sq_abs (t * ψ x - t * ψ y)]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hdiff 2) (by norm_num)
        · exact Real.exp_le_exp.mpr (hdiff.trans (mul_le_mul_of_nonneg_right htr hd))
        · positivity
        · positivity
      _ = _ := by ring
  calc
    _ ≤ ∑ y, |A x y| * ((t ^ 2 / 2) * (d x y ^ 2 * Real.exp (r * d x y))) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (he y) (abs_nonneg _)
    _ = (t ^ 2 / 2) * ∑ y, |A x y| * (d x y ^ 2 * Real.exp (r * d x y)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ u / 2 := (mul_le_mul_of_nonneg_left (hrow x) (by positivity)).trans (by linarith only [htH])

end Phi44.Proofs
