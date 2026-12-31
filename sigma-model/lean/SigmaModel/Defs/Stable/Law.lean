module

public import SigmaModel.Defs.Stable.Polynomials
public import SigmaModel.Statements.Bg.Laws.PolyDense
public import Mathlib.Probability.Moments.Covariance

/-!
# Zero-field graph law and its transform

Nodes x.s1415.stable, x.s1415.coeff (L6387–L6406, L6500–L6501).
The spin space, product sphere law and torus law come from Defs.Spins.
-/

@[expose] public section

open MeasureTheory MvPolynomial
open scoped BigOperators ENNReal RealInnerProductSpace

namespace SigmaModel

noncomputable section

/-- The exponent of the graph's Gibbs density in L6404. -/
def SpinGraph.interaction {V : Type*} {n : ℕ} (g : SpinGraph V) (q : Config V n) : ℝ :=
  ∑ e ∈ g.edges, g.weight e * (@inner ℝ (Amb n) _ (q e.1) (q e.2))

/-- Zero-field Gibbs law with normalized sphere measure at each vertex. -/
def SpinGraph.law {V : Type*} [Fintype V] (g : SpinGraph V) (n : ℕ) :
    Measure (Config V n) :=
  normalize ((productUnif V n).withDensity fun q => ENNReal.ofReal (Real.exp (g.interaction q)))

instance {V : Type*} [Fintype V] (g : SpinGraph V) (n : ℕ) :
    IsFiniteMeasure (g.law n) := by
  unfold SpinGraph.law
  infer_instance

/-- Continuity of the finite bond exponent. -/
theorem SpinGraph.continuous_interaction {V : Type*} {n : ℕ} (g : SpinGraph V) :
    Continuous (g.interaction : Config V n → ℝ) := by
  unfold SpinGraph.interaction
  fun_prop

/-- The graph law is a probability in positive dimension. -/
theorem SpinGraph.isProbabilityMeasure_law {V : Type*} [Fintype V] {n : ℕ}
    (g : SpinGraph V) (hn : 0 < n) : IsProbabilityMeasure (g.law n) :=
  isProbabilityMeasure_gibbs hn g.continuous_interaction

/-- The signed complex source at a single site, summed over all sites in L6403. -/
def rotorSource {V : Type*} [Fintype V] {d : ℕ}
    (z : V × Fin (d + 1) → ℂ) (q : Config V (d + 1)) : ℂ :=
  ∑ i, (Complex.I * z (i, 0) * ((q i : Amb (d + 1)) 0 : ℂ) +
    ∑ a : Fin d, z (i, a.succ) * ((q i : Amb (d + 1)) a.succ : ℂ))

/-- The unnormalized transform of L6402–L6405. -/
def SpinGraph.transform {V : Type*} [Fintype V] (g : SpinGraph V) {d : ℕ}
    (z : V × Fin (d + 1) → ℂ) : ℂ :=
  ∫ q, Complex.exp (rotorSource z q + (g.interaction q : ℂ)) ∂productUnif V (d + 1)

/-- The normalized transform of L6406. -/
def SpinGraph.normalizedTransform {V : Type*} [Fintype V] (g : SpinGraph V) {d : ℕ}
    (z : V × Fin (d + 1) → ℂ) : ℂ :=
  g.transform z / g.transform (0 : V × Fin (d + 1) → ℂ)

/-- The spin dot-product correlation in L6506. -/
def SpinGraph.correlation {V : Type*} [Fintype V] (g : SpinGraph V) (n : ℕ) (x y : V) : ℝ :=
  ∫ q, @inner ℝ (Amb n) _ (q x) (q y) ∂g.law n

/-- The graph of nearest-neighbour torus bonds. The bridge to torusLaw uses sides at least three. -/
def torusSpinGraph (β : ℝ) (t w : ℕ) [NeZero t] [NeZero w] : SpinGraph (Site t w) :=
  { edges := Finset.univ.image fun xi : Site t w × Fin 2 => (xi.1, xi.1 + step t w xi.2)
    weight := fun _ => β }

/-- Absolute coefficient sum in the polynomial ring, prior to restricting to the sphere. -/
def rotorCoeffNorm {σ : Type*} {𝕜 : Type*} [RCLike 𝕜] (p : MvPolynomial σ 𝕜) : ℝ :=
  ∑ a ∈ p.support, ‖p.coeff a‖

end

end SigmaModel
