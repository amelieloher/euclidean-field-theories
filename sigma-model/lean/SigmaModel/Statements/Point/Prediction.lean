module

public import SigmaModel.Defs.Point.Prediction
public import SigmaModel.Defs.Field.Dual
public import SigmaModel.Statements.Spin.Errors
public import SigmaModel.Statements.Loc.Derivatives
public import SigmaModel.Statements.Main

/-! # e.point.square and p.point.predict (L7600–L7661)
All forward predictions use the common Spin recursion. The comparison square is placed in a
lifted patch first, so the same prediction functions can be evaluated on any large enough period.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel

/-- e.point.square, L7602–L7609. The grid and the increasing stiffness branch give
the remaining stiffness and upper bound on the scale. The margin is chosen first.
The factor of sixteen leaves room for the exterior neighbours of the square. -/
def PointSquare.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ (H a Pper : ℝ), 2 ≤ H → 0 < a → 0 < Pper →
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ β : ℝ, H ≤ β → ∀ j : ℕ, j ≤ gridTop n L H β →
      ∀ B : ℝ, IsRemaining n β ((L : ℝ) ^ j) B → B₀ ≤ B →
        let J := pointTop L j Pper B
        j < J ∧ J ≤ gridTop n L H β ∧
        (L : ℝ) ^ j * B ^ (Pper + 2) ≤ (L : ℝ) ^ J ∧
        (L : ℝ) ^ J ≤ a * rBeta n β / 16 ∧
        ∃ B' : ℝ, IsRemaining n β ((L : ℝ) ^ J) B' ∧ B / 2 ≤ B'

/-- e.point.square, L7611–L7615. The same local prediction is the explicit
`pointPred` on every dyadic comparison period. Use `SpinPrediction.Stmt` for the
period-independent tests and `LocHistoryKernels.Stmt` for the forward averaging.
Only descendants in the lifted square enter; hence the integral is measurable and
uniformly bounded whenever the supplied tests are bounded. -/
def PointPredictionPatch.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ), IsBump φ →
    ∀ (L : ℕ) [NeZero L], 4 ≤ L → IsDyadic L →
    ∀ (A : ℝ), 0 < A → ∀ (l : ℕ), 1 ≤ l → ∃ P₀ : ℝ, 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (β B : ℝ) (b : ℕ → ℝ), 0 < β → B₀ ≤ B → ∀ j : ℕ,
    |b j - B| ≤ A → (∀ k ≤ j, 1 ≤ b k) →
    let g := fun _ : ℕ => ordinaryGrid φ L
    let m := L ^ pointTop L j Pper B
    let Q := square (0 : Site 0 0) m
    let M := pointMiddle (0 : Site 0 0) m
    ∀ D : SpinPredictionData n l g b 0,
      (∀ x, Continuous fun q : Config (spinPredWindow g b 0 j x) n =>
        D.test j x (Bg.ambientConfig q)) →
      ∃ P : M → Config Q n → Tensor n l,
        (∀ x, Measurable (P x) ∧ ∃ C : ℝ, ∀ q, ‖P x q‖ ≤ C) ∧
        ∀ (t : ℕ) [NeZero t],
          let sides := towerSide L t (pointTop L j Pper B)
          let X := rectChain sides sides
          ∀ q : Config (X.Grp 0) n, ∀ x : M,
            P x (fun y => q (toTorus (sides 0) y)) =
              pointPred X D β B j (Bg.centeredSite (x : Site 0 0)) q

/-- p.point.predict, L7638–L7653, the two counting estimates in a comparison period.
An injective microscopic support is needed before counting distinct descendants.
`SpinGroupedErrors.Stmt` uses the same `spinAncestorMass`. -/
def PointAncestorCount.Stmt : Prop :=
  ∀ (L : ℕ), 2 ≤ L → ∀ (φ : ℝ → ℝ), IsBump φ →
    let g := fun _ : ℕ => ordinaryGrid φ L
    ∀ (X : TorusChain) (i : ℕ), X.IsCompatible g i →
    ∀ (c : Lattice →₀ ℝ), Set.InjOn (X.per 0).proj (c.support : Set Lattice) →
    let Γ := spinAncestorMass (X.per (0 + i)) g 0 i c
    Real.sqrt (∑ y, (Γ y) ^ 2) ≤ min (c.sum fun _ a => |a|)
      ((L : ℝ) ^ i * Real.sqrt (c.sum fun _ a => a ^ 2))

/-- p.point.predict, L7646–L7654, summation of the leading term. The stiffness
difference is at most linear in the level separation, and L is fixed before ν.
The summable majorant is a polynomial times a geometric sequence. -/
def PointPredictionScaleSum.Stmt : Prop :=
  ∀ (L : ℕ), 2 ≤ L → ∀ (ν D : ℝ), 0 ≤ ν → 0 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ (j : ℕ) (B : ℕ → ℝ), 1 ≤ B j →
    (∀ i < j, B j ≤ B i ∧ B i ≤ B j + D * (j - i : ℕ)) →
    ∀ (N₁ N₂ : ℝ), 0 ≤ N₁ → 0 ≤ N₂ →
      (∑ i ∈ Finset.range j, (B i / B j) ^ ν * ((L : ℝ) ^ i / (B i).sqrt) *
        min N₁ ((L : ℝ) ^ i * N₂)) ≤
        C * ((L : ℝ) ^ j / (B j).sqrt) * min N₁ ((L : ℝ) ^ j * N₂)

/-- p.point.predict, L7611–L7616 and L7629–L7636. A square comparison
period ending at J is also a square period ending at j ≤ J with rescaled top side.
The two chains give identical Spin moments through j. The density and Bayes
integrals only read the common prefix, as in `LocHistoryRestriction.Stmt`. -/
def PointPredictionPrefix.Stmt : Prop :=
  ∀ (n l L t j J : ℕ) [NeZero L] [NeZero t], j ≤ J →
    ∀ (g : ℕ → StepGrid) (b B : ℕ → ℝ) (G : ℕ → Lattice → Lattice → ℝ)
      (β M C : ℝ) (p : ℝ≥0) (D : SpinPredictionData n l g b 0),
    let sides := towerSide L t J
    let prefixSides := towerSide L (L ^ (J - j) * t) j
    SpinPredictionMoments G B j β p M C (rectChain sides sides) D ↔
      SpinPredictionMoments G B j β p M C (rectChain prefixSides prefixSides) D

/-- p.point.predict, L7618–L7626, proof L7629–L7654. Apply `PointReturn.Stmt` to
the defects from `SpinErrorFields.Stmt` at a larger internal accuracy, then use the
history telescope and `PointPredictionScaleSum.Stmt`. `PointAncestorCount.Stmt` gives
the counting bounds. Forward kernels and the bounded Spin tests give measurable predictions.
Use `Isometry.Stmt` on the free tower to obtain the regular steps for `SpinPrediction.Stmt`.
Fix its edge constants before L₀ and enlarge L₀ by the threshold of `Isometry.Stmt`.
Combine the test and moment constants at the requested order. `SpinMeanSetup` supplies the
full form class. Cost uses the scale comparison with A and Spin's moments use M₀. -/
def PointPredictDyadic.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ) (Agrid : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (A Pcut Dlog H M₀ : ℝ), 0 < A → 0 < M₀ →
    LocRegularRules K φ L Agrid A σpoly →
    ∀ (l : ℕ) (p M : ℝ), 1 ≤ l → 2 ≤ p → 0 < M →
    ∃ (C Cpred P₀ : ℝ) (Kpred : ℕ), 0 < C ∧ 0 < Cpred ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (G : ℕ → Lattice → Lattice → ℝ),
      let N := gridTop n L H β
      let s : StepScales n := ⟨L, H, Pcut, Dlog, N⟩
      SpinMeanSetup φ K s A F σpoly β M₀ b B Y κ G →
      LocChordScales s L Pcut Dlog H A β b B →
      ∀ j ≤ N, B₀ ≤ B j →
        let J := pointTop L j Pper (B j)
        ∃ (D : SpinPredictionData n l K.grid b 0)
          (P : pointMiddle (0 : Site 0 0) (L ^ J) →
            Config (square (0 : Site 0 0) (L ^ J)) n → Tensor n l),
          SpinPredictionTests G B j Cpred Kpred D ∧
          (∀ x, Measurable (P x) ∧ ∃ Cx : ℝ, ∀ q, ‖P x q‖ ≤ Cx) ∧
          ∀ (t : ℕ) [NeZero t],
            let sides := towerSide L t J
            let R := sides 0
            let X := rectChain sides sides
            3 ≤ R → LocMarginAt L N j J R R (B j) Pper →
            X.IsAdmitted K.grid s A J →
            SpinPredictionMoments G B j β (max p 8).toNNReal M Cpred X D ∧
            (∀ q : Config (Site R R) n, ∀ x,
              P x (fun y => q (toTorus R y)) =
                pointPred X D β (B j) j (Bg.centeredSite (x : Site 0 0)) q) ∧
            PointPredictionBound β (B j) p M C (L ^ j) (L ^ J) (0 : Site R R)
              (torusLaw β R R n) P

/-- p.point.predict, L7618–L7626 and L7656–L7661.
Use `PointPredictDyadic.Stmt` at 4p, the common lifted construction in
`PointPredictionPatch.Stmt`, then `PointDualTransport.Stmt`, l.mass.sides and
Theorem A. Boundedness at fixed parameters gives local total variation passage.
The statement `SpinPrediction.Stmt` chooses A and σpoly after L₀. Its regular steps come
from `Isometry.Stmt`. Use a larger internal accuracy and `PointPredictionPrefix.Stmt`.
Zero period is the plane. A translated square evaluates the same local map. -/
def PointPredict.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ) (Agrid : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (A Pcut Dlog H M₀ : ℝ), 0 < A → 0 < M₀ →
    LocRegularRules K φ L Agrid A σpoly →
    ∀ (a : ℝ), 0 < a → ∀ (l : ℕ) (p M : ℝ), 1 ≤ l → 2 ≤ p → 0 < M →
    ∃ (C Cpred P₀ : ℝ) (Kpred : ℕ), 0 < C ∧ 0 < Cpred ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (G : ℕ → Lattice → Lattice → ℝ),
      let N := gridTop n L H β
      let s : StepScales n := ⟨L, H, Pcut, Dlog, N⟩
      SpinMeanSetup φ K s A F σpoly β M₀ b B Y κ G →
      LocChordScales s L Pcut Dlog H A β b B →
      ∀ j ≤ N, B₀ ≤ B j →
        let J := pointTop L j Pper (B j)
        ∃ (D : SpinPredictionData n l K.grid b 0)
          (P : pointMiddle (0 : Site 0 0) (L ^ J) →
            Config (square (0 : Site 0 0) (L ^ J)) n → Tensor n l),
          SpinPredictionTests G B j Cpred Kpred D ∧
          (∀ x, Measurable (P x) ∧ ∃ Cx : ℝ, ∀ q, ‖P x q‖ ≤ Cx) ∧
          (∀ (t : ℕ) [NeZero t],
            let sides := towerSide L t J
            let R := sides 0
            let X := rectChain sides sides
            3 ≤ R → X.IsAdmitted K.grid s A J →
            SpinPredictionMoments G B j β (max p 8).toNNReal M Cpred X D ∧
            (∀ q : Config (Site R R) n, ∀ x,
              P x (fun y => q (toTorus R y)) =
                pointPred X D β (B j) j (Bg.centeredSite (x : Site 0 0)) q)) ∧
          ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
            IsModelLaw n a β R μ → ∀ o : Site R R,
              PointPredictionBound β (B j) p M C (L ^ j) (L ^ J) o μ P

/-- l.point.heat, L7684–L7694. On a dyadic period compare the cell average and
the predictions with the coarse harmonic using `SpinMeanCloseness.Stmt`,
`SpinPredictionTests` and `SpinPredictionMoments`. Conditional Jensen and the
bounded local representatives give the moments transferred by `MassSides.Stmt`.
The cell and prediction are evaluated with the same grid origin. -/
def PointPredictionMean.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ) (Agrid : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (A Pcut Dlog H M₀ : ℝ), 0 < A → 0 < M₀ →
    LocRegularRules K φ L Agrid A σpoly →
    ∀ (a : ℝ), 0 < a → ∀ (l Kpred : ℕ) (p M Cpred : ℝ), 1 ≤ l → 2 ≤ p → 0 < M → 0 < Cpred →
    ∃ C P₀ : ℝ, 0 < C ∧ 0 < P₀ ∧ ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (G : ℕ → Lattice → Lattice → ℝ),
      let N := gridTop n L H β
      let s : StepScales n := ⟨L, H, Pcut, Dlog, N⟩
      SpinMeanSetup φ K s A F σpoly β M₀ b B Y κ G →
      ∀ j ≤ N, B₀ ≤ B j →
        let J := pointTop L j Pper (B j)
        ∀ (D : SpinPredictionData n l K.grid b 0)
          (P : pointMiddle (0 : Site 0 0) (L ^ J) →
            Config (square (0 : Site 0 0) (L ^ J)) n → Tensor n l),
          SpinPredictionTests G B j Cpred Kpred D →
          (∀ x, Measurable (P x) ∧ ∃ Cx : ℝ, ∀ q, ‖P x q‖ ≤ Cx) →
          (∀ (t : ℕ) [NeZero t],
            let sides := towerSide L t J
            let R := sides 0
            let X := rectChain sides sides
            3 ≤ R → X.IsAdmitted K.grid s A J →
            SpinPredictionMoments G B j β (max p 8).toNNReal M Cpred X D ∧
            (∀ q : Config (Site R R) n, ∀ x,
              P x (fun y => q (toTorus R y)) =
                pointPred X D β (B j) j (Bg.centeredSite (x : Site 0 0)) q)) →
          ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
            IsModelLaw n a β R μ → ∀ (o : Site R R) (z : Site 0 0),
            let cell := square ((L ^ j) • z) (L ^ j)
            cell ⊆ pointMiddle (0 : Site 0 0) (L ^ J) →
            ∀ x : pointMiddle (0 : Site 0 0) (L ^ J), (x : Site 0 0) ∈ cell →
              eLpNorm (fun q : Config (Site R R) n =>
                (((cell.card : ℝ) * spinAmplitude n l β (B j))⁻¹ •
                  ∑ v ∈ cell, harmonic l (q (o + toTorus R v) : Amb n)) -
                  P x (fun y => q (o + toTorus R y))) 2 μ ≤
                ENNReal.ofReal (C / (B j).sqrt)

end SigmaModel
