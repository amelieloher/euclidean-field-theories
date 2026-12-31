module

public import SigmaModel.Defs.FieldLimit.Basic
public import SigmaModel.Defs.Point.Return
public import SigmaModel.Statements.Bg.Oper.Spectrum
public import SigmaModel.Statements.Bg.Process.Basic

/-! # e.field.observed, e.field.lift, e.field.score, e.field.strong
(L7971–L7998, L8036–L8082, L8155–L8168)

The observations and lifts are those of the existing Point history. A lattice
offset chooses which level-`k` corner represents the origin of the field.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

noncomputable section

/-- The uniform descendant average of the free prediction kernel, L7985–L7986.
This uses the bulk kernel before wrapping. -/
def fieldAveragePred (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (L k : ℕ) (v : Lattice) : ℝ :=
  ((L : ℝ) ^ (2 * k))⁻¹ * ∑ x : Fin 2 → Fin (L ^ k),
    predChain g C 0 k (fun j => (x j : ℕ)) v

/-- Read the level-`k` observation relative to the field origin, L7981. -/
def TorusChain.fieldObserved (X : TorusChain) {J n : ℕ}
    (k : Fin (J + 1)) (o : Lattice) (q : X.LocHistory J n) (z : Lattice) : Amb n :=
  q k ((X.per k).proj (o + z))

/-- The vector score in L8036, with the positive generator sign.
The test rotation sends the spin to the tangent projection of the coordinate vector. -/
def TorusChain.fieldScore (X : TorusChain) {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (k : ℕ) (z : X.Grp k) (q : Config (X.Grp k) n) : Amb n :=
  WithLp.toLp 2 fun j =>
    ((n : ℝ) - 1) * (q z : Amb n) j +
      locWordDeriv [(z, Bg.spinGenerator (q z) (EuclideanSpace.single j 1))]
        (X.locAction g b β k) q

/-- Combine cell masses which wrap to the same coarse site, L7993.
The paper uses this only for a patch that embeds in the observation period. -/
def TorusChain.fieldCoarseWeight (X : TorusChain) (k : ℕ) (o : Lattice)
    (w : Lattice → ℝ) (Z : X.Grp k) : ℝ :=
  ∑' z : {z : Lattice // (X.per k).proj (o + z) = Z}, w z

/-- The coarse rotation of L7993, in the same planes as `pointRotation`. -/
def TorusChain.fieldRotation (X : TorusChain) {n J : ℕ} (k : Fin (J + 1))
    (o : Lattice) (w : Lattice → ℝ) (u : Amb n) (q : X.LocHistory J n) :
    LiftLabel (X.Grp k) n → ℝ :=
  pointRotation (q k) (fun Z => X.fieldCoarseWeight k o w Z • u)

/-- Local conditional gradient in the tangent frame for smooth scalar tests, L7995. -/
def fieldGradient {t w n : ℕ} [NeZero t] [NeZero w]
    (F : (Site t w → Amb n) → ℝ) (q : Config (Site t w) n) :
    FormCalc.Idx (Site t w) n 1 → ℝ :=
  FormCalc.oneArr fun x j => fderiv ℝ F (ambient q) (FormCalc.frame q (x, j))

/-- The functional calculus symbol of the negative half power in L7974. -/
def fieldDualSymbol (T : ℝ) (z : ℝ≥0) : ℂ :=
  ((1 + T * (z : ℝ)).sqrt⁻¹ : ℝ)

/-- The drift residual in L7974 and L8082, using a smooth ambient extension
of the torus potential. The positive generator is the negative of `Bg.spinDiffusionGen`. -/
def fieldDriftSource {R n : ℕ} [NeZero R] (β r : ℝ)
    (V : (Site R R → Amb n) → ℝ)
    (Y : (E2 → ℝ) → (Site R R → Amb n) → Amb n)
    (f : E2 → ℝ) (q : Config (Site R R) n) : EuclideanSpace ℂ (Fin n) :=
  toC (WithLp.toLp 2 fun i =>
    -pointTime β r * Bg.spinDiffusionGen V (fun v => Y f v i) (ambient q) -
      Y (fieldLap f) (ambient q) i)

/-- The resolvent test of L8155, using the bounded form calculus `P`. -/
def fieldResolventTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E) (T : ℝ)
    (Y : (E2 → ℝ) → E) (f : E2 → ℝ) : E :=
  P (Bg.Spectrum.resolventSymbol T) (Y (f + fieldLap f))

end

end SigmaModel
