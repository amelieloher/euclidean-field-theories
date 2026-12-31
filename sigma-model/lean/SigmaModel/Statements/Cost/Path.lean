module

public import SigmaModel.Defs.Cost.Path
public import SigmaModel.Defs.Cost.Cells
public import SigmaModel.Defs.Lift.History
public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Defs.Drift.Setup
public import SigmaModel.Defs.Loc.Geometry
public import SigmaModel.Statements.Loc.Derivatives

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# l.cost.path/i–ii (L5041–L5091)

The sampled paths use the literal history, with each rotation read at its microscopic descendants.
The moment calculation uses `CostAngleChord.Stmt`, `CostAngleTensor.Stmt` and
`CostAngleSpeed.Stmt`. The discarded parts use `CostFixedRotation.Stmt` and
`FormCalc.SlowTests.Stmt`. `RegularSetup` and the rectangle geometry give the history.
`LocHistoryMarginals.Stmt` and bounded continuous rotation paths give integrability.
`Bg.FibreMeasurable.Stmt` covers the slow norm.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- L5062–L5072, moments of both projections along the selected levels. This statement
includes the initial projection, and the last projection at the microscopic level. -/
def CostPathMoments.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (Fclass : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ p : ℝ, 2 ≤ p →
  ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
  ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag Fclass cg cs Cst A σpoly β M₀ b B Y κ Cfree O ε →
    ∀ (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    let X := rectChain t t
    ∀ m₀, Bmin ≤ B m₀ →
    X.IsAdmitted K.grid s A J → 3 ≤ t 0 → m₀ < J →
    (∃ i, J ≤ i ∧ LocMarginAt L s.N m₀ i (t 0) (t 0) (B m₀) Pper) →
    ∀ (j : ℕ) (a : Site (t 0) (t 0)), m₀ ≤ j → L ^ j ∣ t 0 →
    let Q := square a (L ^ j)
    ∀ (S : Finset (Site (t 0) (t 0))), S ⊆ Q →
      (∀ x ∈ S, costCellOf 0 (L ^ m₀) x ⊆ S) →
      ∀ (E : Matrix (Fin n) (Fin n) ℝ), E.transpose = -E → soNormSq E ≤ 1 →
      ∀ i < (costLevels B m₀).length,
        let μ := X.locHistoryLaw (n := n) K.grid b β J
        let path := fun ω x => costPath (fun k => costAncestorSpin K.grid ω k x) E
          (costLevels B m₀)
        let val := fun (f : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ →
            Matrix (Fin n) (Fin n) ℝ) x ω =>
          if x ∈ S then
            let v := ((path ω x)[i]?).getD (0, 0, 0)
            Real.sqrt (B v.1 / B m₀) * Real.sqrt (soNormSq (f v.2))
          else 0
        costSpatialMoment μ p Q (val Prod.fst) + costSpatialMoment μ p Q (val Prod.snd) ≤
          ENNReal.ofReal C

/-- L5049 and L5074–L5079, the random mean squared length at the end of the path.
The sum is over the same coordinate planes as `TraceBound`. -/
def CostPathLength.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (Fclass : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ p : ℝ, 1 < p →
  ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
  ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag Fclass cg cs Cst A σpoly β M₀ b B Y κ Cfree O ε →
    ∀ (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    let X := rectChain t t
    ∀ m₀, Bmin ≤ B m₀ →
    X.IsAdmitted K.grid s A J → 3 ≤ t 0 → m₀ < J →
    (∃ i, J ≤ i ∧ LocMarginAt L s.N m₀ i (t 0) (t 0) (B m₀) Pper) →
    ∀ (j : ℕ) (a : Site (t 0) (t 0)), m₀ ≤ j → L ^ j ∣ t 0 →
    let Q := square a (L ^ j)
    ∀ (S : Finset (Site (t 0) (t 0))), S ⊆ Q →
      (∀ x ∈ S, costCellOf 0 (L ^ m₀) x ⊆ S) →
      let μ := X.locHistoryLaw (n := n) K.grid b β J
      eLpNorm (fun ω =>
        let v := fun E x =>
          costPathFinal (fun k => costAncestorSpin K.grid ω k x) B m₀ E
        let scale := ((L : ℝ) ^ j) ^ 2
        (∑ q ∈ planes n, ∑ x ∈ S,
          ‖Matrix.toEuclideanLin (v (planeGen q.1 q.2) x) (ω 0 x : Amb n)‖ ^ 2) /
          (((n : ℝ) - 1) * scale * (B m₀ / β)) - (S.card : ℝ) / scale)
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * B m₀ ^ (-(1 / 3 : ℝ)))

/-- L5048 and L5081–L5089. The projection-path error is measured after the
forward history average. The margin keeps the support of the fixed-rotation tests inside Q. -/
def CostPathLoss.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (Fclass : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ p p₀ : ℝ, 2 ≤ p → 1 ≤ p₀ →
  ∀ m : ℝ, 1 < m → m < p →
  ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin,
  ∃ D₀ Bmin : ℝ, Pper ≤ D₀ ∧ 1 < Bmin ∧
  ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag Fclass cg cs Cst A σpoly β M₀ b B Y κ Cfree O ε →
    ∀ (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    let X := rectChain t t
    ∀ (m₀ j : ℕ), m₀ < j → Bmin ≤ B j →
    X.IsAdmitted K.grid s A J → 3 ≤ t 0 → m₀ < J →
    (∃ i, J ≤ i ∧ LocMarginAt L s.N m₀ i (t 0) (t 0) (B m₀) Pper) →
    LocMarginAt L s.N m₀ j (t 0) (t 0) (B m₀) Pper →
    FormCalc.IsCostPast n L β p₀ p B j →
    ∀ (a : Site (t 0) (t 0)) (r : ℝ), (L : ℝ) ^ m₀ * B m₀ ^ D₀ ≤ r →
    r ≤ (L : ℝ) ^ j →
    let Q := square a (L ^ j)
    let w := ⌈(L : ℝ) ^ m₀ * B m₀⌉₊
    let inside := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
    ∀ (S : Finset (Site (t 0) (t 0))), S ⊆ inside →
      (∀ x ∈ S, costCellOf 0 (L ^ m₀) x ⊆ S) →
      ∀ (i k : Fin n), i < k →
      let E := planeGen i k
      let U := fun (ω : X.LocHistory J n) =>
        FormCalc.rotArr (𝕜 := ℝ) (fun x => if x ∈ S then 1 else 0)
        (fun x => E - costPathFinal (fun l => costAncestorSpin K.grid ω l x) B m₀ E) (ω 0)
      let Uhat := fun η I => X.liftHat K.grid b (fun ω => U ω I) η
      FormCalc.slowNorm β r Q (2 * m) Uhat (torusLaw β (t 0) (t 0) n) ≤
        ENNReal.ofReal (C * (L : ℝ) ^ j * Real.sqrt (B m₀ / β) * B m₀ ^ (-(1 / 3 : ℝ)))

end SigmaModel

