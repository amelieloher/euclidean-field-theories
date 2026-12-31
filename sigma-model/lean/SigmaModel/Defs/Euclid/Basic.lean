module

public import SigmaModel.Statements.Bg.Gauss2.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean Gibbs measures and ordered tensor arrays

b.clk-tensor-resolvent, b.grad.euclideanCore, P2:L2491–2509, L2566–2569,
L2616–2624, L3083, L3169–3177. Use ordinary coordinates for differentiation
and Euclidean (Hilbert) block norms on all ordered tensor indices.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal ContDiff

namespace SigmaModel

noncomputable section

abbrev EuclidCoord (ι : Type*) (d : ℕ) := ι × Fin d
abbrev EuclidCoords (ι : Type*) (d : ℕ) := EuclidCoord ι d → ℝ
abbrev EuclidIndex (ι : Type*) (d j : ℕ) := Fin j → EuclidCoord ι d
abbrev EuclidTensor (ι : Type*) (d j : ℕ) := EuclidIndex ι d j → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j : ℕ}

/-- The Hilbert norm of an ordered tensor block, with all component labels retained. -/
def euclidBlock (u : EuclidTensor ι d j) (x : Fin j → ι) :
    EuclideanSpace ℝ (Fin j → Fin d) :=
  WithLp.toLp 2 (fun a => u (fun k => (x k, a k)))

def euclidSite (z : EuclidCoords ι d) (x : ι) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun a => z (x, a))

/-- The real Lp norm. Every use in a bound has a MemLp guard or a preceding theorem
establishing it. -/
def euclidLp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (p : ℝ≥0) (f : Ω → E) : ℝ :=
  (eLpNorm f (p : ℝ≥0∞) μ).toReal

def euclidPartition (b : ℝ) (W : EuclidCoords ι d → ℝ) : ℝ :=
  ∫ z, Real.exp (-b * W z)

def euclidLaw (b : ℝ) (W : EuclidCoords ι d → ℝ) : Measure (EuclidCoords ι d) :=
  ENNReal.ofReal (euclidPartition b W)⁻¹ •
    volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-b * W z)))

def euclidFreeEnergy (b : ℝ) (W : EuclidCoords ι d → ℝ) : ℝ :=
  -b⁻¹ * Real.log (euclidPartition b W)

def euclidCov (μ : Measure (EuclidCoords ι d)) (f h : EuclidCoords ι d → ℝ) : ℝ :=
  (∫ z, f z * h z ∂μ) - (∫ z, f z ∂μ) * (∫ z, h z ∂μ)

def euclidGrad (f : EuclidCoords ι d → ℝ) (z : EuclidCoords ι d) : EuclidCoords ι d :=
  fun a => Bg.coordDeriv a f z

def euclidHess (W : EuclidCoords ι d → ℝ) (z : EuclidCoords ι d) :
    EuclidCoord ι d → EuclidCoord ι d → ℝ :=
  fun a c => Bg.coordDeriv c (Bg.coordDeriv a W) z

/-- Strong convexity and a finite upper Hessian bound; the upper bound is permitted
to depend on the finite volume and the smoothing parameter. -/
def EuclidPotential (W : EuclidCoords ι d → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ Bg.HasPolynomialJets W ∧
    (∀ (z v : EuclidCoords ι d), γ * (∑ a, v a ^ 2) ≤ ∑ a, ∑ c, v a * euclidHess W z a c * v c) ∧
    ∃ K : ℝ, ∀ z a c, |euclidHess W z a c| ≤ K

/-- Symmetric block norm envelope for the Hessian, with a weighted second moment.
Diagonal blocks can be large because their distance is zero. -/
def EuclidRange [PseudoMetricSpace ι] (W : EuclidCoords ι d → ℝ)
    (B : ι → ι → ℝ) (a M : ℝ) : Prop :=
  0 < a ∧ 0 ≤ M ∧
  (∀ x y, 0 ≤ B x y ∧ B x y = B y x) ∧
  (∀ z x y (v w : Fin d → ℝ),
    |∑ k, ∑ l, v k * euclidHess W z (x,k) (y,l) * w l| ≤
      B x y * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ *
        ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖) ∧
  (∀ x, ∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * B x y ≤ M)

def euclidRate (γ a M : ℝ) : ℝ :=
  min a (Real.sqrt (γ / (2 * (M + 1))))

def euclidDist [PseudoMetricSpace ι] (x y : Fin j → ι) : ℝ :=
  ∑ k, dist (x k) (y k)

def euclidKernel [PseudoMetricSpace ι] (γ a M : ℝ) (x y : ι) : ℝ :=
  2 / γ * Real.exp (-euclidRate γ a M * dist x y)

/-- The Hessian acting on each ordered tensor index. -/
def euclidMass (W : EuclidCoords ι d → ℝ) (z : EuclidCoords ι d)
    (u : EuclidTensor ι d j) : EuclidTensor ι d j :=
  fun A => ∑ k, ∑ c, euclidHess W z (A k) c * u (Function.update A k c)

/-- Scalar tests for the distributional coordinate derivative. -/
def EuclidCoreTest (φ : EuclidCoords ι d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- Weak derivative in the normalized Gibbs measure, including square integrability.
The defining tests are compactly supported, and no derivative is selected. -/
def EuclidWeakJet (b : ℝ) (W : EuclidCoords ι d → ℝ)
    (u : EuclidCoords ι d → EuclidTensor ι d j)
    (du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ) : Prop :=
  let μ := euclidLaw b W
  (∀ A, MemLp (fun z => u z A) 2 μ) ∧
  (∀ A c, MemLp (fun z => du z A c) 2 μ) ∧
  ∀ A c φ, EuclidCoreTest φ →
    (∫ z, du z A c * φ z ∂μ) =
      ∫ z, u z A * (b * euclidGrad W z c * φ z - Bg.coordDeriv c φ z) ∂μ

/-- H_j u = f in weak form. Polynomial tests include constant tensor components
(P2:L3169) and are legitimate by the Gibbs moment and core theorems. -/
def EuclidSolves (b : ℝ) (W : EuclidCoords ι d → ℝ)
    (f u : EuclidCoords ι d → EuclidTensor ι d j)
    (du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ) : Prop :=
  let μ := euclidLaw b W
  EuclidWeakJet b W u du ∧ (∀ A, MemLp (fun z => f z A) 2 μ) ∧
  ∀ v : EuclidCoords ι d → EuclidTensor ι d j,
    (∀ A, Bg.HasPolynomialJets (fun z => v z A)) →
    (∫ z, b⁻¹ * (∑ A, ∑ c, du z A c * Bg.coordDeriv c (fun t => v t A) z) +
      ∑ A, euclidMass W z (u z) A * v z A ∂μ) =
      ∫ z, ∑ A, f z A * v z A ∂μ

end

end SigmaModel
