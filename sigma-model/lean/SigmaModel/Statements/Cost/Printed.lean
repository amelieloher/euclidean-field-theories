module

public import SigmaModel.Defs.Cost.Path
public import SigmaModel.Defs.Cost.Cells
public import SigmaModel.Defs.Lift.History
public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Defs.Drift.Setup
public import SigmaModel.Defs.Loc.Geometry
public import SigmaModel.Statements.Loc.Derivatives
public import SigmaModel.Statements.Cost.Trace
public import SigmaModel.Statements.Cost.LiftLabels

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Printed forms of l.cost.path and l.cost.labels (Paper 1, L4797-L5091)

The statements here give clauses of the printed lemmas which the older statements of
`Statements/Cost` have only in a weaker form.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc

/-- L4774-L4783 and L4808. The property of the exponent `C_* = C_*(n,p)`: the conclusion of
`CostHigherMoment.Stmt` for one exponent `P`. -/
def CostHigherAt (n : ℕ) (p P : ℝ) : Prop :=
  ∀ L : ℕ, 2 ≤ L → IsDyadic L → ∀ H p₀ : ℝ, 1 ≤ H → 1 ≤ p₀ →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧
      ∀ β : ℝ, H ≤ β → ∀ (j : ℕ), j ≤ gridTop n L H β →
        ∀ B : ℕ → ℝ, (∀ k ≤ j, IsRemaining n β ((L : ℝ) ^ k) (B k)) → B₀ ≤ B j →
        FormCalc.IsCostPast n L β p₀ p B j →
        ∀ k ≤ j, ∀ (R : ℕ) [NeZero R], 3 ≤ R → L ^ k ∣ R → ∀ a : Site R R,
          eLpNorm (FormCalc.traceRatio (n := n) β ((L : ℝ) ^ k * B k ^ (-p₀)) a (L ^ k))
            (⌈4 * p⌉₊ : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (B k ^ P * (B k / β))

/-- l.cost.path, the second display (L5044-L5052 with L4928): the bound of the
projection-path error holds for **every** `D₀ ≥ max(P_per, C_* + 12)`, where `C_* = C_*(n,p)` is
the exponent of l.cost.labels. The other two displays are `CostPathMoments.Stmt` and
`CostPathLength.Stmt`.

Order of the constants (L262, L381-L384, L4761): the exponents `C_* p` are chosen after `n` only;
`L₀` after the bump and the data of the regular class, and `H₀` after `L`, the rules, `P_cut`,
`D_log`, `M₀`, all before the moment orders `p` and `p_-` (here `m`) and before `p₀`; `C` and `Pmin`
after these; `Bmin` ("sufficiently large `B_j`") after `Pper`, and it is even independent of `D₀`.
`CostPathLoss.Stmt` follows. -/
def CostPathLossPrinted.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ Cstar : ℝ → ℝ,
  (∀ p : ℝ, 2 ≤ p → 0 < Cstar p ∧ CostHigherAt n p (Cstar p)) ∧
  ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (Fclass : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ p : ℝ, 2 ≤ p → ∀ p₀ : ℝ, 1 ≤ p₀ →
  ∀ m : ℝ, 1 < m → m < p →
  ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin,
  ∃ Bmin : ℝ, 1 < Bmin ∧ ∀ D₀ ≥ max Pper (Cstar p + 12),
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

/-- `CostLabelOneCopy.Stmt` for given `n`, with the lower bound `q₀ p p_-` of `q` given in advance
and `p`, `p_-` chosen after `L₀`. -/
def CostLabelOneCopyAt (n : ℕ) (q₀ : ℝ → ℝ → ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ) (Ag : ℕ → ℝ) (Fclass : FormClass), IsBump φ →
  ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), LocRegularRules K φ L Ag A σpoly →
  ∀ P D H M₀ p₀ : ℝ, 0 < A → 1000 ≤ P → 2 ≤ H → 0 < M₀ → 1 ≤ p₀ →
  ∀ p m : ℝ, 2 ≤ p → 1 < m → m < p →
  ∀ q ≥ q₀ p m, ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
  ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
    (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    (∀ i, IsForm Fclass (κ i)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
    let X := rectChain t t
    ∀ (j m₀ k : ℕ), k ≤ m₀ → Bmin ≤ B j →
    LiftRegularHistory (L := L) K H P D A M₀ β Pper s b B Y t t J m₀ →
    LocMarginAt L s.N m₀ j (t 0) (t 0) (B m₀) Pper →
    IsCostPast n L β p₀ p B j →
    ∀ (a : Site (t 0) (t 0)) (r : ℝ), (L : ℝ) ^ k ≤ r →
    let Q := square a (L ^ j)
    let w := 10 * L ^ k
    let innerSquare := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let ν := torusLaw β (t 0) (t 0) n
    let Λ := LiftLabel (X.Grp (0 + k)) n
    let h := X.liftCopy K.grid 0 k
    ∀ v, IsExteriorWeight ν Q m v →
    ∀ (F : Λ → X.LocHistory J n → ℝ),
      (∀ α, X.IsLocFuture k (F α) ∧ MemLp (F α) (ENNReal.ofReal q) μ) →
      (∀ α ω, F α ω ≠ 0 → X.liftResamplingSites K.grid k {α.1} ⊆ innerSquare) →
    ∀ (V : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 1 → ℝ)
      (dV : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 2 → ℝ),
      Measurable V → Measurable dV →
      (∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η) ∧
        IsClass (boxCls β Q dV η) (boxArr Q dV η) ∧
        WithLp.toLp 2 (boxCls β Q V η, boxCls β Q dV η) ∈
          extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1) →
      costOneTestNorm β Q V dV ≤ 1 →
      let U := fun η I => X.liftHat K.grid b
        (fun ω => costOneAction h (fun α => F α ω) (ω 0) I) η
      |costBoxPairing β Q v U V| ≤
        C * (L : ℝ) ^ k * Real.sqrt (B k / β) * Bg.MixedNorm.squareNorm μ q F

/-- `CostLabelTwoCopy.Stmt` for given `n`, with the lower bound `q₀ p p_-` of `q` given in advance
and `p`, `p_-` chosen after `L₀` and `H₀`. -/
def CostLabelTwoCopyAt (n : ℕ) (q₀ : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (Fclass : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ p₀ : ℝ, 1 ≤ p₀ →
  ∀ Cstar : ℝ, 0 ≤ Cstar →
  ∀ p m : ℝ, 2 ≤ p → 1 < m → m < p →
  ∀ q ≥ q₀ p m, ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
  ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag Fclass cg cs Cst A σpoly β M₀ b B Y κ Cfree O ε →
    ∀ (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    let X := rectChain t t
    ∀ (j m₀ k : ℕ), k ≤ m₀ → Bmin ≤ B j →
    X.IsAdmitted K.grid s A J → 3 ≤ t 0 → m₀ < J →
    (∃ i, J ≤ i ∧ LocMarginAt L s.N m₀ i (t 0) (t 0) (B m₀) Pper) →
    LocMarginAt L s.N m₀ j (t 0) (t 0) (B m₀) Pper →
    IsCostPast n L β p₀ p B j →
    (∀ l ≤ m₀, ∀ (R : ℕ) [NeZero R], 3 ≤ R → L ^ l ∣ R → ∀ a : Site R R,
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ l * B l ^ (-p₀)) a (L ^ l))
        (⌈4 * p⌉₊ : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (B l ^ Cstar * (B l / β))) →
    ∀ (a : Site (t 0) (t 0)) (r : ℝ), (L : ℝ) ^ k ≤ r →
    let Q := square a (L ^ j)
    let w := 10 * L ^ k
    let innerSquare := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let ν := torusLaw β (t 0) (t 0) n
    let Λ := LiftLabel (X.Grp (0 + k)) n
    let h := X.liftCopy K.grid 0 k
    ∀ v, IsExteriorWeight ν Q m v →
    ∀ (F : Λ → Λ → X.LocHistory J n → ℝ),
      (∀ α α' ω, F α α' ω = -F α' α ω) →
      (∀ α α', X.IsLocFuture k (F α α') ∧ MemLp (F α α') (ENNReal.ofReal q) μ) →
      (∀ α α' ω, F α α' ω ≠ 0 →
        X.liftResamplingSites K.grid k {α.1, α'.1} ⊆ innerSquare) →
    ∀ (V : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 2 → ℝ),
      Measurable V →
      (∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η)) →
      (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt β) (boxCls β Q V η) ∂ν) ≤ 1 →
      let U := fun η I => X.liftHat K.grid b
        (fun ω => costTwoAction h (Matrix.of fun α α' => F α α' ω) (ω 0) I) η
      |costBoxPairing β Q v U V| ≤
        C * ((L : ℝ) ^ k) ^ 2 * (B k / β) * B k ^ Cstar * pairNorm μ q F

/-- `CostLabelOneLift.Stmt` for given `n`, with the lower bound `q₀ p p_-` of `q` given in advance
and `p`, `p_-` chosen after `L₀`. -/
def CostLabelOneLiftAt (n : ℕ) (q₀ : ℝ → ℝ → ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ) (Ag : ℕ → ℝ) (Fclass : FormClass), IsBump φ →
  ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), LocRegularRules K φ L Ag A σpoly →
  ∀ (d : ℕ → ℕ) (c₀ C₀ : ℝ), (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < c₀ → c₀ ≤ C₀ →
  ∀ P D H M₀ p₀ : ℝ, 0 < A → 1000 ≤ P → 2 ≤ H → 0 < M₀ → 1 ≤ p₀ →
  ∀ p m : ℝ, 2 ≤ p → 1 < m → m < p →
  ∀ q ≥ q₀ p m, ∃ C Csupp : ℝ, 0 ≤ C ∧ 1 ≤ Csupp ∧ ∀ (Jorder : ℕ) (Cjet : ℕ → ℝ),
  ∃ Pmin : ℝ, 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
  ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
    (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    (∀ i, IsForm Fclass (κ i)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
    let X := rectChain t t
    ∀ (j m₀ k : ℕ), k ≤ m₀ → Bmin ≤ B j →
    LiftRegularHistory (L := L) K H P D A M₀ β Pper s b B Y t t J m₀ →
    LocMarginAt L s.N m₀ j (t 0) (t 0) (B m₀) Pper →
    IsCostPast n L β p₀ p B j →
    ∀ U : ℕ → LiftStepData n L,
    LiftProductFamily U K φ Ag Fclass σpoly A d c₀ C₀ Jorder m₀ Cjet b κ Cfree →
    ∀ (a : Site (t 0) (t 0)) (r : ℝ), (L : ℝ) ^ k ≤ r →
    let Q := square a (L ^ j)
    let w := ⌈Csupp * (L : ℝ) ^ k * (1 + Real.log (B k)) ^ 18⌉₊
    let innerSquare := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let ν := torusLaw β (t 0) (t 0) n
    let Λ := LiftLabel (X.Grp k) n
    ∀ v, IsExteriorWeight ν Q m v →
    ∀ (F : Λ → X.LocHistory J n → ℝ),
      (∀ α, X.IsLocFuture k (F α) ∧ MemLp (F α) (ENNReal.ofReal q) μ) →
      (∀ α st, F α st ≠ 0 →
        X.pinDescendants K.grid k {α.1} ⊆ (innerSquare : Set (Site (t 0) (t 0)))) →
    ∀ (V : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 1 → ℝ)
      (dV : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 2 → ℝ),
      Measurable V → Measurable dV →
      (∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η) ∧
        IsClass (boxCls β Q dV η) (boxArr Q dV η) ∧
        WithLp.toLp 2 (boxCls β Q V η, boxCls β Q dV η) ∈
          extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1) →
      costOneTestNorm β Q V dV ≤ 1 →
      let W := X.pinHatOne U K.grid b k (fun st α => F α st)
      |costBoxPairing β Q v W V| ≤
        C * (L : ℝ) ^ k * Real.sqrt (B k / β) * Bg.MixedNorm.squareNorm μ q F

/-- `CostLabelTwoLift.Stmt` for given `n`, with the lower bound `q₀ p p_-` of `q` given in advance
and `p`, `p_-` chosen after `L₀` and `H₀`. -/
def CostLabelTwoLiftAt (n : ℕ) (q₀ : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (Fclass : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ (d : ℕ → ℕ) (c₀ C₀ : ℝ), (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < c₀ → c₀ ≤ C₀ →
  ∀ p₀ : ℝ, 1 ≤ p₀ →
  ∀ Cstar : ℝ, 0 ≤ Cstar →
  ∀ p m : ℝ, 2 ≤ p → 1 < m → m < p →
  ∀ q ≥ q₀ p m, ∃ C Csupp : ℝ, 0 ≤ C ∧ 1 ≤ Csupp ∧ ∀ (Jorder : ℕ) (Cjet : ℕ → ℝ),
  ∃ Pmin : ℝ, 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
  ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag Fclass cg cs Cst A σpoly β M₀ b B Y κ Cfree O ε →
    ∀ (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    let X := rectChain t t
    ∀ (j m₀ k : ℕ), k ≤ m₀ → Bmin ≤ B j →
    X.IsAdmitted K.grid s A J → 3 ≤ t 0 → m₀ < J →
    (∃ i, J ≤ i ∧ LocMarginAt L s.N m₀ i (t 0) (t 0) (B m₀) Pper) →
    LocMarginAt L s.N m₀ j (t 0) (t 0) (B m₀) Pper →
    IsCostPast n L β p₀ p B j →
    (∀ l ≤ m₀, ∀ (R : ℕ) [NeZero R], 3 ≤ R → L ^ l ∣ R → ∀ a : Site R R,
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ l * B l ^ (-p₀)) a (L ^ l))
        (⌈4 * p⌉₊ : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (B l ^ Cstar * (B l / β))) →
    ∀ U : ℕ → LiftStepData n L,
    LiftProductFamily U K φ Ag Fclass σpoly A d c₀ C₀ Jorder m₀ Cjet b κ Cfree →
    ∀ (a : Site (t 0) (t 0)) (r : ℝ), (L : ℝ) ^ k ≤ r →
    let Q := square a (L ^ j)
    let w := ⌈Csupp * (L : ℝ) ^ k * (1 + Real.log (B k)) ^ 18⌉₊
    let innerSquare := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let ν := torusLaw β (t 0) (t 0) n
    let Λ := LiftLabel (X.Grp k) n
    ∀ v, IsExteriorWeight ν Q m v →
    ∀ (F : Λ → Λ → X.LocHistory J n → ℝ),
      (∀ α α' st, F α α' st = -F α' α st) →
      (∀ α α', X.IsLocFuture k (F α α') ∧ MemLp (F α α') (ENNReal.ofReal q) μ) →
      (∀ α α' st, F α α' st ≠ 0 →
        X.pinDescendants K.grid k {α.1, α'.1} ⊆ (innerSquare : Set (Site (t 0) (t 0)))) →
    ∀ (V : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 2 → ℝ),
      Measurable V → (∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η)) →
      (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt β) (boxCls β Q V η) ∂ν) ≤ 1 →
      let W := X.pinHatTwo U K.grid b k (fun st => Matrix.of fun α α' => F α α' st)
      |costBoxPairing β Q v W V| ≤
        C * ((L : ℝ) ^ k) ^ 2 * (B k / β) * B k ^ Cstar * pairNorm μ q F

/-- l.cost.labels, L4799-L4809, with the dependence of `q₀` printed at L4808: `q₀ p p_-` (here
`p_-` is `m`) depends on `n`, `p`, `p_-` only and is chosen before the bump, the grid, `L`, `H`,
`P_cut`, `D_log`, the observation parameters and `C_*`. The thresholds `L₀` and `H₀` are chosen
before the moment orders `p`, `p_-` (L262, L381-L384, L4761). The four parts are one and two labels,
for the copy `J = I_{0,k}` and for the lift `J = U_{0,k}`; each implies the statement of
`Statements/Cost/Labels.lean` or `Statements/Cost/LiftLabels.lean` with the same name. -/
def CostLabelsOrder.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ q₀ : ℝ → ℝ → ℝ,
    (∀ p m : ℝ, 2 ≤ p → 1 < m → m < p → 2 ≤ q₀ p m) ∧
    CostLabelOneCopyAt n q₀ ∧ CostLabelTwoCopyAt n q₀ ∧
    CostLabelOneLiftAt n q₀ ∧ CostLabelTwoLiftAt n q₀

end SigmaModel
