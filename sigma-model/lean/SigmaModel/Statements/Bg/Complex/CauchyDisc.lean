module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Liouville

/-!
# b.cauchy-disc

`l.count.contract` uses the two normalized remainder lists of L6949–L6962. At each
point of the real segment, L7030–L7039 provides holomorphy in the disc and the common
circle bound. Finite coordinate tests allow independently chosen chart points and
unit directions for every entry, also when the full list is infinite. In
`l.count.slope/continuation` at L7172–L7189, scalar local uniform convergence already
handles evaluation at moving real times. The scalar derivative estimate is Mathlib's
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`.
-/

@[expose] public section

open Metric Set
open scoped BigOperators

namespace SigmaModel.Bg

/-- `r` is the radius available at every real center, `B` the circle bound and `w`
the given nonnegative weights. The Lipschitz factor is exactly `B / r`. -/
noncomputable def CauchyDisc.Stmt : Prop := by
  classical
  exact ∀ {ι : Type*} (Y : ι → Type*) [∀ i, Nonempty (Y i)]
    (f : ℂ → ∀ i, Y i → ℂ) (w : ι → ℝ) (s : Set ℝ) (r B : ℝ),
    Convex ℝ s → 0 < r → 0 ≤ B → (∀ i, 0 ≤ w i) →
    (∀ x ∈ s, ∀ i y,
      DiffContOnCl ℂ (fun z => f z i y) (ball (x : ℂ) r)) →
    (∀ x ∈ s, ∀ z ∈ sphere (x : ℂ) r, ∀ A : Finset ι,
      ∀ y : ∀ i : A, Y i, ∑ i : A, w i * ‖f z i (y i)‖ ≤ B) →
    ∀ x ∈ s, ∀ x' ∈ s,
      let values := fun i => Set.range (fun y : Y i => w i * ‖f x' i y - f x i y‖)
      (∀ i, BddAbove (values i)) ∧
      Summable (fun i => sSup (values i)) ∧
      (∑' i, sSup (values i)) ≤ B / r * |x' - x|

end SigmaModel.Bg
