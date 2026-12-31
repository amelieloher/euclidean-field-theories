module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import SigmaModel.Defs.Plane

/-!
# t.mass.plane (L6584–L6594, L6618–L6633)

Support on a half-plane is a measurable factorization up to almost-everywhere
equality. This includes observables depending on infinitely many spins.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel

/-- Dependence of an observable on a set of sites, up to equality in the law. -/
def MassSupportedAE {n : ℕ} (μ : Measure (Config (Site 0 0) n)) (A : Set (Site 0 0))
    (F : Config (Site 0 0) n → ℝ) : Prop :=
  ∃ f : Config A n → ℝ, Measurable f ∧ F =ᵐ[μ] fun q => f fun x => q x

/-- Orthogonal invariance of a real (L^2) observable in the plane law. -/
def MassInvariantAE {n : ℕ} (μ : Measure (Config (Site 0 0) n))
    (F : Config (Site 0 0) n → ℝ) : Prop :=
  ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, (fun q => F (rotConfig g q)) =ᵐ[μ] F

/-- The all-sector or invariant (L^2) covariance estimate at every slab width. -/
def MassSlabBound {n : ℕ} (μ : Measure (Config (Site 0 0) n))
    (sector : (Config (Site 0 0) n → ℝ) → Prop) (m : ℝ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ F G : Config (Site 0 0) n → ℝ,
    MemLp F 2 μ → MemLp G 2 μ → sector F → sector G →
    MassSupportedAE μ {x | coordInt x.1 ≤ 0} F →
    MassSupportedAE μ {x | t ≤ (coordInt x.1 : ℝ)} G →
    |covariance F G μ| ≤ Real.exp (-(t * m)) * Real.sqrt (variance F μ * variance G μ)

end SigmaModel
