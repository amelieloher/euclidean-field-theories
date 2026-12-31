module

public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Defs.Field.Dual
public import SigmaModel.Defs.Lift.History
public import SigmaModel.Defs.Spin.Prediction

/-!
# e.point.square, e.point.project, p.point.predict (L7580–L7587, L7602–L7625)

The forward average is the same literal history integral as in Lift.
The predictors start at level zero and use the normalized harmonic prediction data from Spin.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

noncomputable section

/-- Last level of the comparison square in L7602. -/
def pointTop (L j : ℕ) (Pper B : ℝ) : ℕ :=
  j + ⌈(Pper + 2) * Real.logb (L : ℝ) B⌉₊

/-- Middle half of a square, in cyclic coordinates based at its lower left corner.
The comparison squares are dyadic and their sides are divisible by four. -/
def pointMiddle {t w : ℕ} (o : Site t w) (side : ℕ) : Finset (Site t w) :=
  square (o + ((↑(side / 4), ↑(side / 4)) : Site t w)) (side / 2)

/-- The prediction in L7613 on a period that admits the observations through `j`. -/
def pointPred {n l : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (X : TorusChain) (D : SpinPredictionData n l g b 0) (β B : ℝ)
    (j : ℕ) (x : Lattice) (q : Config (X.Grp 0) n) : Tensor n l :=
  (D.amplitude j x / spinAmplitude n l β B) • WithLp.toLp 2
    (fun I => X.liftHat (J := j) g b
      (fun h => D.eval (X.per j) j x (h ⟨j, Nat.lt_succ_self j⟩) I) q)

/-- The closed span of the conditional gradients in the one-form space. -/
def pointGradientSpan {ι : Type*} [Fintype ι] {n : ℕ} (ν : Measure (Config ι n)) :
    Submodule ℝ (FormCalc.FormSp ℝ ν 1) :=
  (Submodule.span ℝ {d | ∃ f, WithLp.toLp 2 (f, d) ∈
    FormCalc.extGraph ℝ ν (fun _ => 1) 0}).topologicalClosure

local instance {ι : Type*} [Fintype ι] {n : ℕ} (ν : Measure (Config ι n)) :
    CompleteSpace (pointGradientSpan ν) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The orthogonal projection in L7580 onto the closed span of conditional gradients. -/
def pointProjection {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w))
    (U : Config (Site t w) n → FormCalc.Idx (Site t w) n 1 → ℝ)
    (η : Config (Site t w) n) : FormCalc.FormSp ℝ (condLaw β Q η) 1 :=
  (pointGradientSpan (condLaw β Q η)).starProjection (FormCalc.boxCls β Q U η)

/-- The conditional norm of the orthogonal projection in L7580. -/
def pointProjectionNorm {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w))
    (U : Config (Site t w) n → FormCalc.Idx (Site t w) n 1 → ℝ)
    (η : Config (Site t w) n) : ℝ :=
  ‖pointProjection β Q U η‖

/-- p.point.predict, L7621–L7624, the common dual estimate at one period. A finite
sum over the middle half makes the two counting norms explicit. The conditional
dual is the measurable function from `PointDual.Stmt`. -/
def PointPredictionBound {n l R : ℕ} (β B p M C : ℝ) (ell side : ℕ) (o : Site R R)
    (μ : Measure (Config (Site R R) n))
    (P : pointMiddle (0 : Site 0 0) side → Config (square (0 : Site 0 0) side) n → Tensor n l) :
    Prop :=
  ∀ (s : ℝ), 0 < s → ∀ c : pointMiddle (0 : Site 0 0) side → ℝ,
    let V := fun q : Config (Site R R) n => (WithLp.toLp 2 fun I =>
      ((∑ x, c x * ((spinAmplitude n l β B)⁻¹ *
        harmonic l (q (o + toTorus R x) : Amb n) I -
        P x (fun y => q (o + toTorus R y)) I) : ℝ) : ℂ) : EuclideanSpace ℂ (Fin l → Fin n))
    let N₁ := ∑ x, |c x|
    let N₂ := Real.sqrt (∑ x, (c x) ^ 2)
    eLpNorm (pointDual β s (square o side) V) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
      (C * ((ell : ℝ) / (s * B.sqrt) * min N₁ (ell * N₂) + B ^ (-M) * N₁))

end

end SigmaModel
