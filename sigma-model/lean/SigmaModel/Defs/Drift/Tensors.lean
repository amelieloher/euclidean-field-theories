module

public import SigmaModel.Defs.Obs.Free
public import SigmaModel.Statements.Bg.Gauss2.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# p.drift.map, L2246–2277 and L2281–2440

Finite graph-chart tensors keep every numbered occurrence of a site. The same
entry carrier works on the plane, where summability is a separate assertion.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix ENNReal Topology

namespace SigmaModel

/-- An entry of an m-linear tensor at a list of sites and tangent directions. -/
abbrev DriftTensor (d : ℕ) (X : Type) (m : ℕ) :=
  (Fin m → X) → (Fin m → Amb d) → ℝ

/-- Common orthogonal rotations of the tangent directions preserve the tensor (L2182–2186). -/
def IsDriftIsotropic {d m : ℕ} {X : Type} (T : DriftTensor d X m) : Prop :=
  ∀ (R : Amb d ≃ₗᵢ[ℝ] Amb d) (I : Fin m → X) (w : Fin m → Amb d),
    T I (fun a => R (w a)) = T I w

/-- One scalar Hessian and the fourth and sixth derivative tensors. -/
structure DriftTensors (d : ℕ) (X : Type) where
  /-- The scalar Hessian, with the common tangent identity suppressed. -/
  K : X → X → ℝ
  /-- Quartic derivative. -/
  F : DriftTensor d X 4
  /-- Sextic derivative. -/
  G : DriftTensor d X 6

/-- The six coefficients of T*, in their powers of t. -/
structure DriftSeries (d : ℕ) (X : Type) where
  /-- Hessian through order two. -/
  K : Fin 3 → X → X → ℝ
  /-- Quartic tensor through order one. -/
  F : Fin 2 → DriftTensor d X 4
  /-- Sextic tensor at order zero. -/
  G : DriftTensor d X 6

noncomputable section

/-- Evaluate the polynomial series in inverse coupling. -/
def DriftSeries.eval {d : ℕ} {X : Type} (T : DriftSeries d X) (t : ℝ) :
    DriftTensors d X where
  K x y := ∑ a : Fin 3, t ^ (a : ℕ) * T.K a x y
  F I w := ∑ a : Fin 2, t ^ (a : ℕ) * T.F a I w
  G := T.G

/-- Diagonal evaluation of a tensor on a finite field. -/
def DriftTensor.diag {d m : ℕ} {X : Type} [Fintype X] (T : DriftTensor d X m)
    (z : X → Amb d) : ℝ :=
  ∑ I : Fin m → X, T I (fun i => z (I i))

/-- The entry norm of L2275, with a supremum over directions of norm at most one. -/
def driftTensorNorm {d m : ℕ} {X : Type} (dist : X → X → ℝ) (h : ℝ)
    (T : DriftTensor d X m) : ℝ≥0∞ :=
  ⨆ (I : Fin m → X) (w : Fin m → Amb d) (_ : ∀ a, ‖w a‖ ≤ 1),
    ENNReal.ofReal (Real.exp (h * ⨆ (a : Fin m) (b : Fin m), dist (I a) (I b)) * |T I w|)

/-- Fold an entry by fixing the first site lift and summing the lifts of every
other occurrence, even when several occurrences occupy the same projected site. -/
def driftFoldTensor {d m : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    (T : DriftTensor d Lattice (m + 1)) : DriftTensor d X (m + 1) :=
  fun I w => ∑' z : (a : Fin m) → {z : Lattice // P.proj z = I a.succ},
    T (Fin.cons (P.lift (I 0)) fun a => (z a : Lattice)) w

/-- Fourier continuation of a real even convolution kernel. -/
def driftStripSymbol (κ : Lattice → ℝ) (p : Fin 2 → ℂ) : ℂ :=
  ∑' z, (κ z : ℂ) * Complex.cos (∑ a, p a * (z a : ℂ))

/-- The strip norm in L2274. -/
def driftStripNorm (κ : Lattice → ℝ) (h : ℝ) : ℝ≥0∞ :=
  ⨆ (p : Fin 2 → ℂ) (_ : ∀ a, |(p a).im| < h), ENNReal.ofReal ‖driftStripSymbol κ p‖

/-- The affine coefficient of a square-invariant convolution. -/
def driftAffine (κ : Lattice → ℝ) : ℝ :=
  - (∑' x, (x 0 : ℝ) ^ 2 * κ x) / 2

/-- A graph chart at the first coordinate pole. This is `Bg.spinGraphChart`
in the coordinates of the orthogonal complement of that pole. -/
def driftChart {d : ℕ} (u : Amb d) : Amb (d + 1) :=
  WithLp.toLp 2 (Fin.cons (Real.sqrt (1 - ‖u‖ ^ 2)) fun j => u j)

/-- A direction inserted at one site. Summation handles repeated sites
when a list of such directions is differentiated. -/
def driftDerivative {d m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (f : (X → Amb d) → ℝ) : DriftTensor d X m :=
  fun I w => iteratedFDeriv ℝ m f 0 (fun i => Pi.single (I i) (w i))

/-- The normalized observation discrepancy in the common chart, L2255. -/
def driftChartDiscrepancy {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (Q : Matrix Y X ℝ) (u : X → Amb d) (v : Y → Amb d) : ℝ :=
  (∑ y : Y,
    let a := ∑ x, Q y x • driftChart (u x)
    ‖driftChart (v y) - ‖a‖⁻¹ • a‖ ^ 2) / 2

/-- Homogeneous term of the discrepancy, taken by varying all arguments together. -/
def driftChartTerm {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (m : ℕ) (Q : Matrix Y X ℝ) (u : X → Amb d) (v : Y → Amb d) : ℝ :=
  iteratedFDeriv ℝ m (fun z : ℝ => driftChartDiscrepancy Q (z • u) (z • v)) 0
    (fun _ => 1) / (m.factorial : ℝ)

/-- The two signed action terms in L2260–2261, including the area corrections. -/
def driftActionTerms {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (Q : Matrix Y X ℝ) (T : DriftTensors d X) (u : X → Amb d) (v : Y → Amb d) : ℝ × ℝ :=
  (T.F.diag u / 24 + driftChartTerm 4 Q u v - (∑ x, ‖u x‖ ^ 2) / 2,
    T.G.diag u / 720 + driftChartTerm 6 Q u v - (∑ x, ‖u x‖ ^ 4) / 4)

/-- The Gaussian expectations D₂ and D₄ in L2262. Moment integrability
is supplied by the finite Wick formulas applied to the action polynomials. -/
def driftGaussianTerms {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (Q : Matrix Y X ℝ) (T : DriftTensors d X)
    (C : Matrix X X ℝ) (v : Y → Amb d) : ℝ × ℝ :=
  let P := C * Qᵀ
  let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
    fun x y => if x.2 = y.2 then C x.1 y.1 else 0
  let μ := Bg.gaussianCoords 0 S
  let R := fun z : X × Fin d → ℝ =>
    driftActionTerms Q T (fun x =>
      (∑ y, P x y • v y) + (WithLp.toLp 2 fun a => z (x, a))) v
  let a := ∫ z, (R z).1 ∂μ
  (a, (∫ z, (R z).2 ∂μ) - (∫ z, ((R z).1 - a) ^ 2 ∂μ) / 2)

/-- The derivatives of D₂ and D₄. They are used separately in the
triangular formulas of L2375–2408. -/
def driftFiniteCorrections {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (Q : Matrix Y X ℝ) (T : DriftTensors d X) (m : ℕ) :
    DriftTensor d Y m × DriftTensor d Y m :=
  let K := Matrix.of T.K
  let C := (K + Qᵀ * Q)⁻¹
  let D := driftGaussianTerms Q T C
  (driftDerivative (fun v => (D v).1), driftDerivative (fun v => (D v).2))

/-- The map of L2264–2271 on a finite lattice. The statements ensure the
precision has a positive inverse and the chart terms are smooth at zero. -/
def driftFiniteMap {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (Q : Matrix Y X ℝ) (T : DriftTensors d X) (t : ℝ) :
    (m : ℕ) → DriftTensor d Y m :=
  let K := Matrix.of T.K
  let C := (K + Qᵀ * Q)⁻¹
  let D := driftGaussianTerms Q T C
  fun m => driftDerivative (fun v =>
    (if m = 2 then
      (∑ x, ∑ y, (1 - Q * C * Qᵀ : Matrix Y Y ℝ) x y * inner ℝ (v x) (v y)) / 2
      else 0) +
      (if m = 2 then t * (D v).1 else if m = 4 then (D v).1 else 0) +
      t ^ (3 - m / 2) * (D v).2)

/-- Read a tensor of one of the three degrees. -/
def DriftTensors.entry {d : ℕ} {X : Type} (T : DriftTensors d X) :
    (m : ℕ) → DriftTensor d X m
  | 2 => fun I w => T.K (I 0) (I 1) * inner ℝ (w 0) (w 1)
  | 4 => T.F
  | 6 => T.G
  | _ => fun _ _ => 0

/-- A plane tensor periodizes by the same one-lift convention as a scalar
kernel. The folds are used at degrees 2, 4 and 6. -/
def DriftTensors.fold {d : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    (T : DriftTensors d Lattice) : DriftTensors d X :=
  ⟨foldKernel P.lift P.proj T.K, driftFoldTensor P T.F, driftFoldTensor P T.G⟩

/-- The matrix of the weighted mean on compatible finite quotients. -/
def driftAverageMatrix {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] (g : StepGrid) (P : Periods X) (P' : Periods Y) :
    Matrix Y X ℝ :=
  fun Y x => ∑ k ∈ g.block, if P.siteOf g P' Y k = x then g.weight k else 0

/-- Chart as a spin near zero. Outside the graph chart it can be extended by
the pole, since the jets only use a neighbourhood of zero. -/
def driftChartSpin {d : ℕ} (u : Amb d) : Sph (d + 1) :=
  if h : ‖driftChart u‖ = 1 then ⟨driftChart u, by simpa [Metric.mem_sphere, dist_zero_right]⟩
  else ⟨EuclideanSpace.single 0 1, by simp⟩

end

end SigmaModel
