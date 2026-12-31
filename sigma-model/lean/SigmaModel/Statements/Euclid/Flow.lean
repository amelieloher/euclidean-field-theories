module

public import SigmaModel.Defs.Euclid.Flow

/-!
# One-sided Langevin flow by ordinary integral equations
b.clk-stationary-coupling, P2:L2566–2586, L2635.
Use a continuous Gaussian path and the deterministic integral equation. Invariance
follows from the generator on polynomial tests, by a small-time Gaussian Taylor
expansion and Gibbs integration by parts. No stochastic integral is needed.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ContDiff ENNReal NNReal Matrix

namespace SigmaModel

noncomputable section

/-- Dyadic Gaussian bridges on a countable product of independent normals.
At every dyadic scale the consecutive increments are independent centered
normals of variance 2/(b 2^n), and the finer grid agrees on all older times. -/
def EuclidDyadicNoise.Stmt : Prop :=
  ∀ b : ℝ, 0 < b →
    ∃ ν : Measure (ℕ → ℕ → ℝ), IsProbabilityMeasure ν ∧
      (∀ᵐ z ∂ν, ∀ n k, z n 0 = 0 ∧ z (n+1) (2*k) = z n k) ∧
      ∀ n m : ℕ,
        ν.map (fun z (k : Fin m) => z n (k.val+1) - z n k.val) =
          Bg.gaussianCoords 0
            ((2 / (b * (2 : ℝ)^n)) • (1 : Matrix (Fin m) (Fin m) ℝ))

/-- The scalar continuous Gaussian noise. Extend the consistent dyadic values
by uniform limits using Gaussian increment tails on each compact interval. -/
def EuclidScalarNoise.Stmt : Prop :=
  ∀ b : ℝ, 0 < b → ∃ N : EuclidNoise Unit 1, N.IsBrownian b

/-- Independent products of scalar noises give the finite Euclidean coordinates. -/
def EuclidNoiseExists.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (b : ℝ),
    0 < b → ∃ N : EuclidNoise ι d, N.IsBrownian b

/-- A finite-time path supremum majorant, with every finite moment. -/
def EuclidNoiseMoments.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (b : ℝ)
    (N : EuclidNoise ι d), 0 < b → N.IsBrownian b →
    letI := N.space
    ∀ T : ℝ, 0 ≤ T → ∃ m : N.Ω → ℝ,
      StronglyMeasurable m ∧ (∀ p : ℝ≥0, MemLp m (p : ℝ≥0∞) N.law) ∧
      ∀ ξ t, t ∈ Set.Icc 0 T → ‖N.path ξ t‖ ≤ m ξ

/-- Picard iteration for the random ordinary integral equation.
Uniqueness is pathwise. -/
def EuclidFlowExists.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (γ b : ℝ)
    (W : EuclidCoords ι d → ℝ) (N : EuclidNoise ι d),
    0 < b → N.IsBrownian b → EuclidPotential W γ →
    ∃ X : EuclidFlow N, X.IsSolution N W ∧
      ∀ Y : EuclidFlow N, Y.IsSolution N W →
        ∀ ξ z t, 0 ≤ t → X ξ z t = Y ξ z t

/-- Smooth dependence in the initial value and finite-time polynomial growth
of the derivatives in expectation. The constants here may depend on T and volume. -/
def EuclidFlowRegularity.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (γ b : ℝ)
    (W : EuclidCoords ι d → ℝ) (N : EuclidNoise ι d) (X : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → X.IsSolution N W →
    letI := N.space
    (∀ ξ t, 0 ≤ t → ContDiff ℝ ∞ (fun z => X ξ z t)) ∧
    ∀ (r : ℕ) (p : ℝ≥0) (T : ℝ), 1 ≤ p → 0 ≤ T →
      ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ z t, t ∈ Set.Icc 0 T →
        let f := fun ξ => ‖iteratedFDeriv ℝ r (fun u => X ξ u t) z‖
        MemLp f (p : ℝ≥0∞) N.law ∧ euclidLp N.law p f ≤ C * (1 + ‖z‖) ^ k

/-- Variational equation along any continuous path with joint measurability.
The second-moment spatial bound is independent of the upper Hessian bound. -/
def EuclidPropagatorExists.Stmt : Prop :=
  ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (d : ℕ) (γ : ℝ) (W : EuclidCoords ι d → ℝ) (X : Ω → ℝ → EuclidCoords ι d),
    EuclidPotential W γ → Measurable (Function.uncurry X) → (∀ ξ, Continuous (X ξ)) →
    ∃ G : EuclidPropagator Ω ι d, G.IsSolution W X

/-- P2:L2568: quadratic-energy estimate for the pathwise propagator. -/
def EuclidPropagatorBound.Stmt : Prop :=
  ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι] [MeasurableSpace Ω]
    (d : ℕ) (γ a M : ℝ) (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ)
    (X : Ω → ℝ → EuclidCoords ι d) (G : EuclidPropagator Ω ι d),
    EuclidPotential W γ → EuclidRange W B a M → G.IsSolution W X →
    ∀ ξ s t, s ≤ t → ∀ x y (v w : Fin d → ℝ),
      |∑ k, ∑ l, v k * G ξ t s (x,k) (y,l) * w l| ≤
        Real.exp (-γ * (t-s) / 2 - euclidRate γ a M * dist x y) *
          ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ *
          ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖

/-- The pathwise derivative in initial conditions equals the propagator. -/
def EuclidFlowJacobian.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (γ b : ℝ)
    (W : EuclidCoords ι d → ℝ) (N : EuclidNoise ι d) (X : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → X.IsSolution N W →
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ ξ z t c e, 0 ≤ t →
        Bg.coordDeriv e (fun u => X ξ u t c) z = G (ξ,z) t 0 c e

/-- The synchronous flow is contractive in the full Euclidean norm. It is used
only at fixed volume to construct the stationary joint law and the local limits. -/
def EuclidFlowContraction.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (γ b : ℝ)
    (W : EuclidCoords ι d → ℝ) (N : EuclidNoise ι d) (X : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → X.IsSolution N W →
    ∀ ξ z u t, 0 ≤ t →
      ‖(WithLp.toLp 2 (X ξ z t - X ξ u t) : EuclideanSpace ℝ (EuclidCoord ι d))‖ ≤
        Real.exp (-γ * t) * ‖(WithLp.toLp 2 (z-u) : EuclideanSpace ℝ (EuclidCoord ι d))‖

/-- Restarting the ordinary integral equation with shifted independent noise gives
the semigroup identity. Polynomial growth tests have finite moments at each time. -/
def EuclidHeatSemigroup.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (γ b : ℝ)
    (W f : EuclidCoords ι d → ℝ) (N : EuclidNoise ι d) (X : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → X.IsSolution N W →
    Bg.HasPolynomialJets f → ∀ s t, 0 ≤ s → 0 ≤ t →
      euclidHeat N X f (s+t) = euclidHeat N X (euclidHeat N X f t) s

/-- Scalar heat equation and domination on every bounded time interval. The
right derivative at t=0 suffices. This proves Gibbs invariance by cutoff IBP
and justifies the integrated covariance identity. -/
def EuclidHeatEquation.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (γ b : ℝ)
    (W f : EuclidCoords ι d → ℝ) (N : EuclidNoise ι d) (X : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → X.IsSolution N W →
    Bg.HasPolynomialJets f →
    let P := euclidHeat N X f
    (∀ t, 0 ≤ t → Bg.HasPolynomialJets (P t)) ∧
    (∀ z t, 0 ≤ t →
      HasDerivWithinAt (fun s => P s z) (-euclidGenerator b W (P t) z) (Set.Ici 0) t) ∧
    ∀ (r : ℕ) (T : ℝ), 0 ≤ T → ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ z t, t ∈ Set.Icc 0 T →
        ‖iteratedFDeriv ℝ r (P t) z‖ ≤ C * (1 + ‖z‖) ^ k

/-- Stationarity of the Gibbs measure under the one-sided flow. At fixed volume
this follows from integrating the scalar heat equation against the Gibbs density. -/
def EuclidFlowInvariant.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (γ b : ℝ)
    (W : EuclidCoords ι d → ℝ) (N : EuclidNoise ι d) (X : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → X.IsSolution N W →
    letI := N.space
    ∀ t : ℝ, 0 ≤ t →
      ((euclidLaw b W).prod N.law).map (fun p => X p.2 p.1 t) = euclidLaw b W

end

end SigmaModel
