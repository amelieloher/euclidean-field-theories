module

public import SigmaModel.Defs.Spins
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.RCLike.Basic

/-!
# b.polydense

Users p.mass.cylinder, t.mass.plane, u.model.edge and u.s1415.edge at
L285–L298, L6570–L6578 and L6612–L6623.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

/-- Evaluate a coordinate polynomial on its finite set of spin sites. -/
noncomputable def spinPolynomial {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (I : Finset ι) (p : MvPolynomial (I × Fin n) 𝕜) (q : Config ι n) : 𝕜 :=
  p.eval fun xi => RCLike.ofReal ((q xi.1 : Amb n) xi.2)

/-- Approximate any square-integrable test by finite-coordinate polynomials. Use the
row carrier with the weighted law at L6578, or the restricted half-plane/slab carrier
with the corresponding marginal for L6616 and L6623. Taking the mean off preserves
polynomiality and gives centered approximants. The tolerance is arbitrary. -/
def PolyDense.Stmt : Prop :=
  ∀ (ι 𝕜 : Type*) [Countable ι] [RCLike 𝕜] (n : ℕ)
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (F : Config ι n → 𝕜),
    MemLp F 2 μ → ∀ ε : ℝ, 0 < ε →
    ∃ (I : Finset ι) (p : MvPolynomial (I × Fin n) 𝕜),
      eLpNorm (fun q => spinPolynomial I p q - F q) 2 μ < ENNReal.ofReal ε

/-- The compact group average of a local polynomial uses the same finite sites and
is invariant pointwise. The compact orthogonal group action at L6582 and L6623
supplies the continuous linear actions and normalized right Haar measure; invariance
of the spin law there makes this averaging an L² contraction. -/
def PolyGroupAverage.Stmt : Prop :=
  ∀ (ι 𝕜 G : Type*) [Countable ι] [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (haar : Measure G) [IsProbabilityMeasure haar] [haar.IsMulRightInvariant]
    (n : ℕ) (ρ : G → Amb n ≃ₗᵢ[ℝ] Amb n),
    (∀ g h v, ρ (g * h) v = ρ g (ρ h v)) →
    (∀ v, Continuous fun g => ρ g v) →
    ∀ (I : Finset ι) (p : MvPolynomial (I × Fin n) 𝕜),
      ∃ p' : MvPolynomial (I × Fin n) 𝕜,
        (∀ q, spinPolynomial I p' q =
          ∫ g, spinPolynomial I p (rotConfig (ρ g) q) ∂haar) ∧
        (∀ g q, spinPolynomial I p' (rotConfig (ρ g) q) = spinPolynomial I p' q) ∧
        (∀ (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (F : Config ι n → 𝕜),
          MemLp F 2 μ → (∀ g, MeasurePreserving (rotConfig (ρ g)) μ μ) →
          (∀ g, (fun q => F (rotConfig (ρ g) q)) =ᵐ[μ] F) →
          eLpNorm (fun q => spinPolynomial I p' q - F q) 2 μ ≤
            eLpNorm (fun q => spinPolynomial I p q - F q) 2 μ)

end SigmaModel.Bg
