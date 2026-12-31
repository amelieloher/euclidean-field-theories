module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-!
# Averages over signs of polynomials with nonnegative coefficients

Let `p`, `q` be polynomials with nonnegative coefficients in the variables `z i`. The average of `p · exp q` over all changes of signs of the variables is nonnegative, at
every point `z` (`sum_sign_eval_mul_exp_nonneg`): only the monomials that are even in every variable survive. So the integral of a function is nonnegative if the measure is
invariant under the changes of signs and the function is, up to a nonnegative factor, of this form (`integral_nonneg_of_sign_symmetry`). The exponential is expanded inside
a finite sum at a fixed point, so no expansion has to be exchanged with an integral.
-/

public section

open scoped NNReal Classical
open MeasureTheory MvPolynomial

namespace Phi44Eps.Proofs.Ginibre

variable {I : Type*}

/-- The sign `1` for `true` and `-1` for `false`. -/
@[expose] def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Change the signs of the coordinates independently. -/
@[expose] def signAction (e : I → Bool) (z : I → ℝ) : I → ℝ := fun i => boolSign (e i) * z i

/-- Evaluate a polynomial with nonnegative coefficients at real arguments. -/
@[expose] noncomputable def evalPos (z : I → ℝ) : MvPolynomial I ℝ≥0 →+* ℝ := eval₂Hom NNReal.toRealHom z

theorem evalPos_X (z : I → ℝ) (i : I) : evalPos z (X i) = z i := by
  simp only [evalPos, coe_eval₂Hom, eval₂_X]

theorem evalPos_C (z : I → ℝ) (c : ℝ≥0) : evalPos z (C c) = c := by
  simp only [evalPos, coe_eval₂Hom, eval₂_C, NNReal.coe_toRealHom]

private theorem sum_sign_pow_nonneg (t : ℝ) (n : ℕ) : 0 ≤ ∑ b : Bool, (boolSign b * t) ^ n := by
  rw [Fintype.sum_bool]
  simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_pow]
    exact add_nonneg (h.pow_nonneg t) (h.pow_nonneg t)
  · rw [h.neg_pow, add_neg_cancel]

variable [Fintype I]

private theorem sum_sign_monomial_nonneg (z : I → ℝ) (n : I →₀ ℕ) (c : ℝ≥0) :
    0 ≤ ∑ e : I → Bool, evalPos (signAction e z) (monomial n c) := by
  simp only [evalPos, coe_eval₂Hom, eval₂_monomial, NNReal.coe_toRealHom,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), signAction, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (boolSign b * z i) ^ n i)]
  exact mul_nonneg c.coe_nonneg (Finset.prod_nonneg fun i _ => sum_sign_pow_nonneg (z i) (n i))

private theorem sum_sign_eval_nonneg (z : I → ℝ) (p : MvPolynomial I ℝ≥0) :
    0 ≤ ∑ e : I → Bool, evalPos (signAction e z) p := by
  have h : (∑ e : I → Bool, evalPos (signAction e z) p) =
      ∑ e : I → Bool, ∑ n ∈ p.support, evalPos (signAction e z) (monomial n (p.coeff n)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← map_sum, ← p.as_sum]
  rw [h, Finset.sum_comm]
  exact Finset.sum_nonneg fun n _ => sum_sign_monomial_nonneg z n (p.coeff n)

/-- The average over all signs of `p · exp q` is nonnegative if `p` and `q` have nonnegative coefficients. -/
theorem sum_sign_eval_mul_exp_nonneg (z : I → ℝ) (p q : MvPolynomial I ℝ≥0) :
    0 ≤ ∑ e : I → Bool, evalPos (signAction e z) p * Real.exp (evalPos (signAction e z) q) := by
  rw [Real.exp_eq_exp_ℝ]
  have h e := (NormedSpace.expSeries_div_hasSum_exp (evalPos (signAction e z) q)).mul_left (evalPos (signAction e z) p)
  have hs := hasSum_sum (s := (Finset.univ : Finset (I → Bool))) (fun e _ => h e)
  apply hs.nonneg
  intro n
  have hn := sum_sign_eval_nonneg z (p * q ^ n)
  simp only [map_mul, map_pow] at hn
  simpa only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul] using
    mul_nonneg hn (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n.factorial))

/-- The integral of `f` is nonnegative if the measure is invariant under a family `T e` of maps, indexed by the signs `e`, and `f (T e x)` is a nonnegative factor, which does not
depend on `e`, times the value of `p · exp q` at the coordinates `z x` with the signs `e`. -/
theorem integral_nonneg_of_sign_symmetry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (T : (I → Bool) → Ω → Ω) (hT : ∀ e, MeasurePreserving (T e) μ μ)
    (z : Ω → I → ℝ) (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (p q : MvPolynomial I ℝ≥0) (hf : Integrable f μ)
    (h : ∀ e x, f (T e x) = w x * (evalPos (signAction e (z x)) p * Real.exp (evalPos (signAction e (z x)) q))) :
    0 ≤ ∫ x, f x ∂μ := by
  have hsum : 0 ≤ ∫ x, (∑ e : I → Bool, f (T e x)) ∂μ := by
    apply integral_nonneg
    intro x
    simp only [h, ← Finset.mul_sum]
    exact mul_nonneg (hw x) (sum_sign_eval_mul_exp_nonneg (z x) p q)
  rw [integral_finsetSum _ (f := fun e x => f (T e x)) (fun e _ => (hT e).integrable_comp_of_integrable hf)] at hsum
  have he (e : I → Bool) : (∫ x, f (T e x) ∂μ) = ∫ x, f x ∂μ := by
    rw [← integral_map (hT e).aemeasurable, (hT e).map_eq]
    rw [(hT e).map_eq]
    exact hf.aestronglyMeasurable
  simp only [he, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : 0 < ((Finset.univ : Finset (I → Bool)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨fun _ => true, Finset.mem_univ _⟩
  exact nonneg_of_mul_nonneg_right hsum hcard

end Phi44Eps.Proofs.Ginibre
