module

public import SigmaModel.Defs.Loc.History
public import SigmaModel.Defs.Spin.Amplitude
public import SigmaModel.Defs.Spin.Harmonic

/-!
# Prediction across a prefix

p.spin.prediction and u.s89.recursion (L3504–L3548), l.spin.errors
(L3556–L3567). Each test has a lifted finite support independent of the period.
The reverse expectation uses the Loc history kernel.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

noncomputable section

/-- A finite Lp estimate, with measurability of the selected representative. -/
def SpinLpLe {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (p : ℝ≥0) (f : X → E) (C : ℝ) : Prop :=
  StronglyMeasurable f ∧ eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal C

/-- The support at relative depth m, for a starting site x at level k. -/
def spinPredWindow (g : ℕ → StepGrid) (b : ℕ → ℝ) (k m : ℕ) (x : Lattice) :
    Finset Lattice :=
  spinWindow (ancestor g k x m) (spinRadius 1 (b (k + m)))

/-- One family of tests and alignment factors for each level and site (L3505, L3522–L3526). -/
structure SpinPredictionData (n l : ℕ) (g : ℕ → StepGrid) (b : ℕ → ℝ) (k : ℕ) where
  /-- F_{k+m}^x on its local square. -/
  test : ∀ (m : ℕ) (x : Lattice), (spinPredWindow g b k m x → Amb n) → Tensor n l
  /-- a_{k+m}^x. -/
  factor : ℕ → Lattice → ℝ

namespace SpinPredictionData

variable {n l k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
variable (D : SpinPredictionData n l g b k)

/-- Product of all alignment factors before level k+m, including the empty product. -/
def amplitude (m : ℕ) (x : Lattice) : ℝ :=
  ∏ h ∈ Finset.range m, D.factor h x

/-- Evaluate a test on a period at a lifted starting site. -/
def eval {G : Type} [AddCommGroup G] (T : Periods G) (m : ℕ) (x : Lattice)
    (q : Config G n) : Tensor n l :=
  D.test m x (Bg.ambientConfig (spinRestrict T (spinPredWindow g b k m x) q))

/-- Defect D_i^x with both levels displayed. -/
def defect (X : TorusChain) (m : ℕ) (x : Lattice)
    (q : Config (X.Grp (k + m)) n) (V : Config (X.Grp (k + m + 1)) n) : Tensor n l :=
  D.eval (X.per (k + m)) m x q -
    D.factor m x • D.eval (X.per (k + m + 1)) (m + 1) x V

end SpinPredictionData

namespace TorusChain

variable (X : TorusChain) {n : ℕ}

/-- Iterating the explicit Bayes kernels gives the prediction of a level-k test
at later observations. LocHistoryKernels identifies it with conditioning on the future. -/
def spinBelowIter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (k : ℕ) (F : Config (X.Grp k) n → E) :
    (m : ℕ) → Config (X.Grp (k + m)) n → E
  | 0 => F
  | m + 1 => fun V => ∫ q, spinBelowIter g b β k F m q ∂X.locBelow g b β (k + m) V

end TorusChain

end

end SigmaModel
