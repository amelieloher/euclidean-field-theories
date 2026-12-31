module

public import SigmaModel.Defs.Drift.Tensors
public import SigmaModel.Defs.Drift.TorusIntegrals
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# p.drift.map, L2181–2192 and L2246–2440

The plane coefficients are related to finite quotient jets and to the pointwise
limit of the finite chart maps. Periodization always uses a fixed first lift.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel

noncomputable section

/-- Differences of the six coefficients, in their respective norms. -/
def driftSeriesNorm {d : ℕ} (a : ℝ) (T T' : DriftSeries d Lattice) : ℝ≥0∞ :=
  (∑ j, driftStripNorm (fun x => T.K j 0 x - T'.K j 0 x) a) +
    (∑ j, driftTensorNorm (fun x y => euclNorm (y - x)) a (fun I w => T.F j I w - T'.F j I w)) +
    driftTensorNorm (fun x y => euclNorm (y - x)) a (fun I w => T.G I w - T'.G I w)

/-- Exponential entry bound and separate multilinearity of an input tensor.
A bound in this norm gives absolute summability after a loss in the rate. -/
def IsDriftTensor {d m : ℕ} (h : ℝ) (T : DriftTensor d Lattice m) : Prop :=
  driftTensorNorm (fun x y => euclNorm (y - x)) h T < ∞ ∧
  (∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ, ∀ w, T I w = A w) ∧
  ∀ x I w, T (fun k => x + I k) w = T I w

/-- The scalar neighbourhood in L2310–2315. Both the symbol and its
convolution entries have absolute convergence in their indicated domains. -/
def IsDriftScalar (F : FormClass) (h ε : ℝ) (κ : Lattice → ℝ) : Prop :=
  Summable (fun x => |κ x| * Real.exp (h * (∑ i, |(x i : ℝ)|))) ∧
  (∑' x, κ x) = 0 ∧
  (∀ x, κ (quarterTurn x) = κ x ∧ κ (swapAxes x) = κ x) ∧
  ∃ κ₀, IsForm F κ₀ ∧
    Summable (fun x => |κ₀ x| * Real.exp (h * (∑ i, |(x i : ℝ)|))) ∧
    driftStripNorm (κ - κ₀) h ≤ ENNReal.ofReal ε

/-- At a fixed real t a map for sides Ls and s. The average matrix is the
existing grid average, and the data are the periodizations of the plane jets. -/
def driftSquareMap {d : ℕ} (φ : ℝ → ℝ) (L s : ℕ) [NeZero L] [NeZero s]
    (T : DriftTensors d Lattice) (t : ℝ) (m : ℕ) : DriftTensor d (Site s s) m :=
  let P := Periods.square (L * s) (L * s)
  let P' := Periods.square s s
  driftFiniteMap (driftAverageMatrix (ordinaryGrid φ L) P P') (T.fold P) t m

/-- The plane map, as the limit of the finite chart formula at every fixed
list of external sites and tangent directions. -/
def IsDriftPlaneMap {d : ℕ} (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (T : DriftTensors d Lattice) (t : ℝ) (M : DriftTensors d Lattice) : Prop :=
  ∀ (m : ℕ), m = 2 ∨ m = 4 ∨ m = 6 →
    ∀ (I : Fin m → Lattice) (w : Fin m → Amb d),
      Tendsto (fun s : ℕ => driftSquareMap φ L (s + 3) T t m
        (fun a => (Periods.square (s + 3) (s + 3)).proj (I a)) w) atTop (𝓝 (M.entry m I w))

/-- The order-m tensor is the derivative of the actual unmasked energy on
each quotient, with the powers of t through degree 3 - m/2. -/
def IsDriftEnergyJet {d : ℕ} (sym : Finset (Bool × Bool × Bool))
    (κ : Lattice → ℝ) (a : PolyCoef) (T : DriftSeries d Lattice) : Prop :=
  ∀ (s : ℕ) [NeZero s], 3 ≤ s → ∀ (m : ℕ), m = 2 ∨ m = 4 ∨ m = 6 →
    let P := Periods.square s s
    ∀ (I : Fin m → Site s s) (w : Fin m → Amb d) (j : ℕ), j < 4 - m / 2 →
      iteratedDeriv j (fun t => ((T.eval t).fold P).entry m I w) 0 =
        iteratedDeriv j (fun t => driftDerivative (fun v : Site s s → Amb d =>
          driftFormalEnergy P sym κ a (fun x => driftChartSpin (v x)) t) I w) 0

/-- All six coefficients are localized translation-invariant entries. Scalar
kernels are written as convolutions so that their strip norm is literal. -/
def IsDriftJetLocal {d : ℕ} (h : ℝ) (T : DriftSeries d Lattice) : Prop :=
  (∀ j, ∃ κ, T.K j = convKer κ ∧
    Summable (fun x => |κ x| * Real.exp (h * ∑ i, |(x i : ℝ)|)) ∧
    (∑' x, κ x) = 0 ∧ ∀ x, κ (quarterTurn x) = κ x ∧ κ (swapAxes x) = κ x) ∧
  (∀ j, IsDriftTensor h (T.F j)) ∧ IsDriftTensor h T.G

/-- The formal congruence of L2285–2286, with derivatives at t = 0.
`M` is the plane chart map evaluated on the input path. -/
def DriftMapMatches {d : ℕ} (M : ℝ → DriftTensors d Lattice)
    (T' : DriftSeries d Lattice) (α ζ : ℝ) : Prop :=
  ∀ (m : ℕ), m = 2 ∨ m = 4 ∨ m = 6 →
    ∀ (I : Fin m → Lattice) (w : Fin m → Amb d) (j : ℕ), j < 4 - m / 2 →
      iteratedDeriv j (fun t => (M t).entry m I w) 0 =
        iteratedDeriv j (fun t =>
          driftCoupling α ζ t * (T'.eval (t / driftCoupling α ζ t)).entry m I w) 0

end

end SigmaModel
