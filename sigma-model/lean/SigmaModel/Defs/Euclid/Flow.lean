module

public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Additive-noise paths and deterministic variational equation
b.clk-stationary-coupling, b.clk-tensor-resolvent, P2:L2566–2586, L2616–2635.
Only ordinary time integrals of continuous paths are used. The one-sided noise
and joint stationary law are supplied by existence statements.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ContDiff ENNReal NNReal Matrix

namespace SigmaModel

noncomputable section

/-- A realization of the common Gaussian forcing. Its laws and path properties
are asserted separately by EuclidNoise.IsBrownian. -/
structure EuclidNoise (ι : Type) (d : ℕ) where
  Ω : Type
  space : MeasurableSpace Ω
  law : @Measure Ω space
  path : Ω → ℝ → EuclidCoords ι d

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

def EuclidNoise.IsBrownian (N : EuclidNoise ι d) (b : ℝ) : Prop :=
  letI := N.space
  IsProbabilityMeasure N.law ∧
  Measurable (Function.uncurry N.path) ∧
  (∀ ξ, Continuous (N.path ξ) ∧ N.path ξ 0 = 0) ∧
  ∀ (m : ℕ) (s t : Fin m → ℝ),
    (∀ i, 0 ≤ s i ∧ s i ≤ t i) →
    (∀ i j, i < j → t i ≤ s j) →
    N.law.map (fun ξ i => N.path ξ (t i) - N.path ξ (s i)) =
      Measure.pi (fun i => Bg.gaussianCoords (0 : EuclidCoords ι d)
        ((2 * (t i - s i) / b) • (1 : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)))

abbrev EuclidFlow (N : EuclidNoise ι d) :=
  N.Ω → EuclidCoords ι d → ℝ → EuclidCoords ι d

/-- Additive-noise integral equation. Continuity and joint measurability are part
of the solution property. The derivative in initial conditions is asserted later. -/
def EuclidFlow.IsSolution (N : EuclidNoise ι d) (W : EuclidCoords ι d → ℝ)
    (X : EuclidFlow N) : Prop :=
  letI := N.space
  Measurable (fun p : N.Ω × EuclidCoords ι d × ℝ => X p.1 p.2.1 p.2.2) ∧
  ∀ ξ z, Continuous (X ξ z) ∧
    ∀ t : ℝ, 0 ≤ t →
      X ξ z t = z + N.path ξ t - ∫ s in 0..t, euclidGrad W (X ξ z s)

/-- Variational propagators, with initial and final times both explicit. -/
abbrev EuclidPropagator (Ω ι : Type) (d : ℕ) :=
  Ω → ℝ → ℝ → Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ

def EuclidPropagator.IsSolution {Ω : Type} [MeasurableSpace Ω]
    (W : EuclidCoords ι d → ℝ) (X : Ω → ℝ → EuclidCoords ι d)
    (G : EuclidPropagator Ω ι d) : Prop :=
  Measurable (fun p : Ω × ℝ × ℝ => G p.1 p.2.1 p.2.2) ∧
  (∀ ξ s, G ξ s s = 1) ∧
  ∀ ξ s t c e,
    HasDerivAt (fun r => G ξ r s c e)
      (-(∑ k, euclidHess W (X ξ t) c k * G ξ t s k e)) t

def euclidGenerator (b : ℝ) (W f : EuclidCoords ι d → ℝ) (z : EuclidCoords ι d) : ℝ :=
  ∑ c, (euclidGrad W z c * euclidGrad f z c -
    b⁻¹ * Bg.coordDeriv c (Bg.coordDeriv c f) z)

def euclidHeat (N : EuclidNoise ι d) (X : EuclidFlow N)
    (f : EuclidCoords ι d → ℝ) (t : ℝ) (z : EuclidCoords ι d) : ℝ :=
  letI := N.space
  ∫ ξ, f (X ξ z t) ∂N.law

/-- A source propagated back by the transpose of the variational equation (P2:L2584). -/
def euclidVectorHeat (N : EuclidNoise ι d) (X : EuclidFlow N)
    (G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d)
    (f : EuclidCoords ι d → EuclidCoords ι d) (t : ℝ)
    (z : EuclidCoords ι d) (c : EuclidCoord ι d) : ℝ :=
  letI := N.space
  ∫ ξ, ∑ e, G (ξ,z) t 0 e c * f (X ξ z t) e ∂N.law

def euclidResponseIntegral (N : EuclidNoise ι d) (X : EuclidFlow N)
    (G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d)
    (f : EuclidCoords ι d → EuclidCoords ι d) (z : EuclidCoords ι d) (c : EuclidCoord ι d) : ℝ :=
  ∫ t in Set.Ioi 0, euclidVectorHeat N X G f t z c

/-- A joint stationary law for the synchronous flow. In particular the same initial
coupling is used simultaneously for all sources of a velocity. -/
def EuclidPairStationary (N : EuclidNoise ι d) (X Y : EuclidFlow N)
    (ν : Measure (EuclidCoords ι d × EuclidCoords ι d)) : Prop :=
  letI := N.space
  IsProbabilityMeasure ν ∧
  ∀ t : ℝ, 0 ≤ t →
    (ν.prod N.law).map (fun p => (X p.2 p.1.1 t, Y p.2 p.1.2 t)) = ν

end

end SigmaModel
