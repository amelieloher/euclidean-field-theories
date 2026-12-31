module

public import Mathlib.Basic.Real.Basic

/-!
# b.mcshane

Extension of Lipschitz functions from a set of sites, for a distance function and without a metric instance.
-/

@[expose] public section

namespace SigmaModel.Bg

/-- Extension for a distance function, without a metric instance on the sites (L2819–L2855, L6087, L6155). -/
def McShane.Stmt : Prop :=
  ∀ {X : Type*} (ρ : X → X → ℝ), (∀ x, ρ x x = 0) → (∀ x y, ρ x y = ρ y x) →
    (∀ x y z, ρ x z ≤ ρ x y + ρ y z) →
    ∀ (S : Set X) (f : X → ℝ) (K : ℝ), 0 ≤ K → (∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * ρ x y) →
      ∃ g : X → ℝ, (∀ x ∈ S, g x = f x) ∧ ∀ x y, |g x - g y| ≤ K * ρ x y

end SigmaModel.Bg
