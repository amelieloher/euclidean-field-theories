module

public import SigmaModel.Defs.Spins
public import SigmaModel.Statements.Bg.Sphere.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# b.sphere-heat, b.path-process

Carriers for the finite-spin heat and its path laws. The sign and speed of the
generator are those of L213–L226. The finite-dimensional laws serve L462,
L490–L493 and L8087.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ContDiff BigOperators

namespace SigmaModel.Bg

noncomputable section

/-- Strong continuity and the semigroup law on nonnegative time. -/
structure IsProcessC0 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ≥0 → E →L[ℝ] E) : Prop where
  zero : P 0 = 1
  add : ∀ s t, P (s + t) = P s * P t
  continuous : ∀ f, Continuous (fun t => P t f)

/-- A conservative positive contraction semigroup on continuous real tests. -/
structure IsProcessFeller {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)) : Prop where
  c0 : IsProcessC0 C(X, ℝ) P
  contractive : ∀ t, ‖P t‖ ≤ 1
  positive : ∀ t f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P t f x
  «constant» : ∀ t, P t 1 = 1

/-- Negative of the positive form generator for the free spins. -/
def freeSpinGen {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (F : (ι → Amb n) → ℝ) (v : ι → Amb n) : ℝ :=
  ∑ x, ∑ a : RotPlane n, rotDeriv x (planeGenerator a) (rotDeriv x (planeGenerator a) F) v

/-- Negative of the positive form generator in the density proportional to exp(-V). -/
def spinDiffusionGen {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (V F : (ι → Amb n) → ℝ) (v : ι → Amb n) : ℝ :=
  freeSpinGen F v -
    ∑ x, ∑ a : RotPlane n, rotDeriv x (planeGenerator a) V v * rotDeriv x (planeGenerator a) F v

/-- The normalized Gibbs density for an ambient energy. -/
def spinEnergyLaw {ι : Type*} [Fintype ι] {n : ℕ} (V : (ι → Amb n) → ℝ) :
    Measure (Config ι n) :=
  normalize ((productUnif ι n).withDensity
    fun q => ENNReal.ofReal (Real.exp (-V (ambientConfig q))))

/-- Restrict a continuous ambient test to configurations. -/
def onSpins {ι : Type*} {n : ℕ} {E : Type*} [TopologicalSpace E]
    (F : (ι → Amb n) → E) (hF : Continuous F) : C(Config ι n, E) :=
  ⟨F ∘ ambientConfig, hF.comp (continuous_pi fun x =>
    continuous_subtype_val.comp (continuous_apply x))⟩

/-- Right time derivative at zero in the norm of the underlying space. -/
def HasProcessGenerator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ≥0 → E →L[ℝ] E) (f g : E) : Prop :=
  HasDerivWithinAt (fun t : ℝ => P t.toNNReal f) g (Set.Ici 0) 0

/-- Fourth power of the state-space distance from the initial point. -/
def processFourthTest {X : Type*} [MetricSpace X] (x : X) : C(X, ℝ) :=
  ⟨fun y => dist y x ^ 4, (continuous_id.dist continuous_const).pow 4⟩

/-- Extension of a real transition operator to complex tests. -/
def processComplex {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (A : C(X, ℝ) →L[ℝ] C(X, ℝ)) (f : C(X, ℂ)) : C(X, ℂ) :=
  let reF : C(X, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
  let imF : C(X, ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
  ⟨fun x => (A reF x : ℂ) + Complex.I * (A imF x : ℂ), by fun_prop⟩

/-- A future test is propagated by the preceding time increment, then multiplied. -/
def processIter {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)) :
    List (ℝ≥0 × C(X, ℂ)) → C(X, ℂ)
  | [] => 1
  | (s, f) :: l => f * processComplex (P s) (processIter P l)

/-- Product of tests along a path, at the cumulative times starting at t. -/
def processProd {X : Type*} [TopologicalSpace X] (path : C(ℝ≥0, X)) :
    ℝ≥0 → List (ℝ≥0 × C(X, ℂ)) → ℂ
  | _, [] => 1
  | t, (s, f) :: l => f (path t) * processProd path (t + s) l

end

end SigmaModel.Bg
