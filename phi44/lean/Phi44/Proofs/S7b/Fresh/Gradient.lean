module

public import Phi44.Proofs.S7b.Fresh.LocalKernel
public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S7b.Fresh.ObservableMoment
import Phi44.Proofs.S7b.Fresh.ObservableKernel

/-!
# The localized derivative of the transported observable

Use the three terms of the product rule and sum the two column indices.
The resulting moment factor sits at the derivative site, as needed
to apply the one-index inverse in paper line 1608.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Fresh

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The spatial constant for the derivative of the quadratic form. -/
@[expose] public noncomputable def observableCost (a r : ℝ) :=
  coerciveExpMass (r - a) ^ 2 * coerciveExpMass (r - (a / 24 + a / 8 + a / 8)) +
    2 * (coerciveExpMass (r - a / 2) * coerciveExpMass (r - a) *
      coerciveExpMass (a / 2 - (a / 24 + a / 4)))

public theorem observableCost_nonneg {a r : ℝ} (ha : 0 < a) (hr : 2 * a < r) :
    0 ≤ observableCost a r := by
  unfold observableCost
  have := (coerciveExpMass_pos (show 0 < r - a by linarith)).le
  have := (coerciveExpMass_pos (show 0 < r - a / 2 by linarith)).le
  have := (coerciveExpMass_pos (show 0 < r - (a / 24 + a / 8 + a / 8) by linarith)).le
  have := (coerciveExpMass_pos (show 0 < a / 2 - (a / 24 + a / 4) by linarith)).le
  positivity

/-- (L^2) spatial bound on each derivative of the transported entry.
Both the form and column sizes are uniform in the torus. -/
public theorem transported_partial_local {a r U Cbar : ℝ} (ha : 0 < a) (hr : 2 * a < r)
    (hU : 0 ≤ U) (hCbar : 0 ≤ Cbar)
    (M : TorusSite (b * n) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hmove : ∀ e h, M e ≤ Real.exp ((a / 24) * torusDist h e) * M h)
    {μ : Measure (TorusField (b * n))}
    {Q : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ}
    {J : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ}
    (hQ : ∀ x u, ContDiff ℝ 1 fun φ => Q φ x u)
    (hJ : ∀ x y, ContDiff ℝ ∞ fun φ => J φ x y)
    (hQa : ∀ x u, eLpNorm (fun φ => Q φ x u) 2 μ ≤ ENNReal.ofReal (Cbar * U * localTwo r M x u))
    (hQa' : ∀ i x u, eLpNorm (sitePartial i fun φ => Q φ x u) 2 μ ≤
      ENNReal.ofReal (Cbar * U * localThree r M i x u))
    (hJb : ∀ φ x y, |J φ x y| ≤ U * kernel a x (scaleSite b y))
    (hJb' : ∀ φ i x y, |sitePartial i (fun ψ => J ψ x y) φ| ≤
      U * (kernel (a / 2) i (scaleSite b y) * kernel (a / 2) x (scaleSite b y)))
    (i : TorusSite (b * n)) (y z : TorusSite n) :
    eLpNorm (sitePartial i fun φ => ((J φ)ᵀ * Q φ * J φ) y z) 2 μ ≤
      ENNReal.ofReal (Cbar * U ^ 3 * observableCost a r *
        (M i * kernel (a / 8) i (scaleSite b y) * kernel (a / 8) i (scaleSite b z))) := by
  let p := scaleSite b y
  let q := scaleSite b z
  let d := a / 2
  let E := M i * kernel (a / 8) i p * kernel (a / 8) i q
  let T (x u : TorusSite (b * n)) :=
    (kernel d i p * kernel d x p) * localTwo r M x u * kernel a u q +
      kernel a x p * localThree r M i x u * kernel a u q +
      kernel a x p * localTwo r M x u * (kernel d i q * kernel d u q)
  have hc := transported_partial_lp hQ hJ
    (fun x u => Cbar * U * localTwo r M x u) (fun j x u => Cbar * U * localThree r M j x u)
    (fun x y => U * kernel a x (scaleSite b y))
    (fun j x y => U * (kernel d j (scaleSite b y) * kernel d x (scaleSite b y)))
    (fun x u => mul_nonneg (mul_nonneg hCbar hU) (localTwo_nonneg _ hM _ _))
    (fun j x u => mul_nonneg (mul_nonneg hCbar hU) (localThree_nonneg _ hM _ _ _))
    (fun x y => mul_nonneg hU (kernel_nonneg _ _ _))
    (fun j x y => mul_nonneg hU (mul_nonneg (kernel_nonneg _ _ _) (kernel_nonneg _ _ _)))
    hQa hQa' hJb hJb' i y z
  refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
  have hf := first_derivative_kernel ha hr M hM hmove i p q
  have hf' := first_derivative_kernel ha hr M hM hmove i q p
  have hg := form_derivative_kernel ha hr M hM hmove i p q
  have hsym (x u : TorusSite (b * n)) : localTwo r M x u = localTwo r M u x :=
    sum_congr rfl fun e _ => by ring
  have hform : ∑ x, ∑ u, kernel a x p * localThree r M i x u * kernel a u q ≤
      (coerciveExpMass (r - a) ^ 2 * coerciveExpMass (r - (a / 24 + a / 8 + a / 8))) * E := by
    simpa only [kernel_comm a p, E] using hg
  have hfirst :
      ∑ x, ∑ u, (kernel d i p * kernel d x p) * localTwo r M x u * kernel a u q ≤
        (coerciveExpMass (r - d) * coerciveExpMass (r - a) *
          coerciveExpMass (d - (a / 24 + a / 4))) * E := by
    simpa only [d, E, mul_sum, mul_assoc, kernel_comm (a / 2) p] using hf
  have hlast :
      ∑ x, ∑ u, kernel a x p * localTwo r M x u * (kernel d i q * kernel d u q) ≤
        (coerciveExpMass (r - d) * coerciveExpMass (r - a) *
          coerciveExpMass (d - (a / 24 + a / 4))) * E := by
    rw [sum_comm]
    have hR : M i * kernel (a / 8) i q * kernel (a / 8) i p = E := by unfold E; ring
    rw [hR] at hf'
    refine le_trans (le_of_eq ?_) hf'
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [hsym x u, kernel_comm (a / 2) q u]
    change _ = kernel d i q * (kernel d u q * localTwo r M u x * kernel a x p)
    ring
  have hz : (∑ x, ∑ u, T x u) ≤ observableCost a r * E := by
    unfold T
    simp only [sum_add_distrib]
    refine (add_le_add (add_le_add hfirst hform) hlast).trans_eq ?_
    unfold observableCost d
    ring
  change _ ≤ Cbar * U ^ 3 * observableCost a r * E
  rw [mul_assoc (Cbar * U ^ 3)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hz (by positivity))
  simp only [mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by unfold T d p q; ring

end Phi44.Proofs.Fresh
