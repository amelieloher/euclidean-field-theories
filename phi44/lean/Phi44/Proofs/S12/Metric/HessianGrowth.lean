module

public import Phi44.Proofs.S12.Metric.FieldVariation
import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# The fluctuating fine Hessian

The mean Hessian equation at line 3986 needs a first-order bound for
the difference of the fine Hessian from the reference precision.
Integrating the growth bound of (S2) gives it with twice the field
in the growth envelope. The site moments of (S3) allow this power.
-/

open Matrix Real Finset
open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- At each entry, the (S2) third derivative bound and the tuned bound
at zero control the Hessian error needed at paper line 3986. -/
public theorem metric_hessian_growth {r D A : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hA : 0 ≤ A)
    {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    (P : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hzero : ∀ x y, |hessian H 0 x y - P x y| ≤ A * env r 1 ![x, y])
    (hthird : ∀ φ xs, |derivEntry 3 H φ xs| ≤ D * envGrowth r 1 xs φ)
    (φ : TorusField N) (x y : TorusSite N) :
    |hessian H φ x y - P x y| ≤
      (convexExpMass r * D + A) * envGrowth r 1 ![x, y] (fun u => 2 * φ u) := by
  let f := fun z : TorusField N => hessian H z x y
  let L : TorusField N →L[ℝ] TorusField N := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _
  let F := fun z : TorusField N => f (L z)
  have hdiff := hH.differentiable_iteratedFDeriv (m := 2)
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
  have hf : Differentiable ℝ f :=
    hdiff.continuousMultilinear_apply_const (fun i => Pi.single (![x, y] i) (1 : ℝ))
  have hF : Differentiable ℝ F := hf.comp L.differentiable
  have hd (z : TorusField N) (u : TorusSite N) :
      sitePartial u f z = derivEntry 3 H z ![u, x, y] := by
    change fderiv ℝ (fun w => derivEntry 2 H w ![x, y]) z (Pi.single u 1) = _
    unfold derivEntry
    rw [hdiff.differentiableAt.iteratedFDeriv_succ_apply_left']
    have he : Fin.cons u ![x, y] = ![u, x, y] := by
      funext i
      fin_cases i <;> rfl
    simp only [← he, Fin.cons_zero, Fin.cons_succ, Fin.tail_def]
  have hpart (z : TorusField N) (u : TorusSite N) :
      sitePartial u F z = (1 / 2 : ℝ) * sitePartial u f (L z) := by
    change sitePartial u (f ∘ L) z = _
    rw [sitePartial, fderiv_comp _ (hf (L z)) L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ f (L z) ((1 / 2 : ℝ) • Pi.single u 1) = _
    rw [map_smul, smul_eq_mul, sitePartial]
  have hbound (z u) : |sitePartial u F z| ≤ (D / 2) *
      envGrowth r 1 ![u, x, y] (fun w => z w / 2) := by
    rw [hpart, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hd]
    have he : L z = fun w => z w / 2 := by funext w; change (1 / 2 : ℝ) * z w = _; ring
    rw [he]
    rw [show D / 2 = (1 / 2) * D by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hthird _ _) (by norm_num)
  have hvar := transfer_field_variation hr (div_nonneg hD (by norm_num)) x y F hF hbound ((2 : ℝ) • φ)
  have he : L ((2 : ℝ) • φ) = φ := by funext w; change (1 / 2 : ℝ) * (2 * φ w) = _; ring
  have hvar' : |hessian H φ x y - hessian H 0 x y| ≤
      (convexExpMass r * D) * envGrowth r 1 ![x, y] (fun u => 2 * φ u) := by
    have hh : ((2 : ℝ) • φ) = fun u => 2 * φ u := rfl
    have hd' : 2 * convexExpMass r * (D / 2) = convexExpMass r * D := by ring
    simp only [F, f, he, map_zero] at hvar
    simpa only [hh, hd'] using hvar
  have henv : env r 1 ![x, y] ≤ envGrowth r 1 ![x, y] (fun u => 2 * φ u) := by
    simp only [env, envGrowth, Pi.one_apply, one_mul]
    refine sum_le_sum fun p _ => ?_
    have hp : 1 ≤ ∑ u, exp (-r * torusDist p u + |2 * φ u|) := by
      refine le_trans ?_ (single_le_sum (fun q _ => exp_nonneg _) (mem_univ p))
      rw [coercive_dist_self, mul_zero, zero_add]
      exact one_le_exp (abs_nonneg _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp
      (exp_nonneg (-r * ∑ i, torusDist p (![x, y] i)))
  have hsplit : hessian H φ x y - P x y =
      (hessian H φ x y - hessian H 0 x y) + (hessian H 0 x y - P x y) := by ring
  rw [hsplit]
  refine (abs_add_le ..).trans ((add_le_add hvar'
    ((hzero x y).trans (mul_le_mul_of_nonneg_left henv hA))).trans_eq ?_)
  ring

end Phi44.Proofs
