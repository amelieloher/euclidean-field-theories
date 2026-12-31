module

public import SigmaModel.Defs.Point.Return
public import SigmaModel.Statements.Field.Dual
public import SigmaModel.Defs.Spin.Divergence
public import SigmaModel.Defs.Loc.Geometry
public import SigmaModel.Defs.Cluster.Grid
public import SigmaModel.Statements.Bg.Lattice.Basic
public import SigmaModel.Statements.Cost.LiftLabels
public import SigmaModel.Statements.Lift.History

/-! # e.point.weak, e.point.project and l.point.return (L7517–L7595)
The microscopic conditional identities use the fixed conditional density.
A history can be stopped at the input level, as at L8051. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- e.point.weak, L7543–L7557. Before disintegration, pair the average of the
input weak divergence against a microscopic cylinder test. Smooth lift kernels
supply the conditional coordinate derivatives, and the score errors and the
divergence are square integrable in the history. Uses l.pin.descent. -/
def PointAdjointTelescope.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → ∀ (T : ℕ → ℕ) [∀ i, NeZero (T i)], 3 ≤ T 0 →
    ∀ (g : ℕ → StepGrid) (Cgrid : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ), 0 < β →
    let X := rectChain T T
    ∀ (J i : ℕ) (hi : i ≤ J), X.IsCompatible g J → (∀ k < J, (g k).IsRegular Cgrid ∧ 0 < b k) →
    ∀ (D : ℕ → LiftStepData n L)
      (A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ)
      (f : X.LocHistory J n → ℝ),
      let μ := X.locHistoryLaw (n := n) g b β J
      let E := X.pointLiftErrors g b β D i hi A
      (∀ k < i, ∀ a d, ∃ V : ((X.Grp k ⊕ X.Grp (k + 1)) → Amb n) → ℝ,
        SpinCOne V ∧ ∀ q₀ q₁, (D k).kernel X k q₀ q₁ a d =
          V (Sum.elim (fun x => (q₀ x : Amb n)) fun x => (q₁ x : Amb n))) →
      X.IsLocFuture i A → X.IsLocFuture i f →
      MemLp A 2 μ → MemLp f 2 μ → MemLp E 2 μ →
      (∀ᵐ h ∂μ, SpinWeakDivergence (pointInputLaw X g b β i h)
        (fun q x => liftGenerator (A (Function.update h ⟨i, by omega⟩ q)) x (q x))
        (fun q => f (Function.update h ⟨i, by omega⟩ q))) →
      let ν := torusLaw β (T 0) (T 0) n
      let V := X.pointLifted g b (fun h => X.pointLiftedArray D h 0 i (Nat.zero_le _)) A
      ∀ G : LocalFun (Site (T 0) (T 0)) n,
        (∫ q, (X.liftHat g b f q : ℂ) * G.val q ∂ν) =
          (∫ q, ∑ x, ∑ k, (V q x k : ℂ) * G.grad q x k ∂ν) -
            ∫ q, (X.liftHat g b E q : ℂ) * G.val q ∂ν

/-- e.point.weak, L7559–L7566. With the field supported in Q, smooth
exterior cylinder multipliers pass through the global identity. Disintegrate using
`Bg.CondLawFubini.Stmt` and the countable tests of `PointDual.Stmt`; conditional
L² bounds from Fubini permit closure in all the test components. -/
def PointWeak.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ β : ℝ, 0 < β →
    let μ := torusLaw β R R n
    ∀ (Q : Finset (Site R R)) (f e : Config (Site R R) n → ℝ)
      (V : Config (Site R R) n → Site R R → Amb n),
      Measurable f → Measurable e → Measurable V →
      MemLp f 2 μ → MemLp e 2 μ → MemLp V 2 μ →
      (∀ q x, x ∉ Q → V q x = 0) →
      (∀ G : LocalFun (Site R R) n,
        (∫ q, (f q : ℂ) * G.val q ∂μ) =
          (∫ q, ∑ x, ∑ k, (V q x k : ℂ) * G.grad q x k ∂μ) -
            ∫ q, (e q : ℂ) * G.val q ∂μ) →
      PointWeakIdentity β Q μ f e V

/-- e.point.project, L7580–L7587. The countable smooth tests give
measurability of the gradient projection norm. The resolvent of δd fixes the
closed span of gradients (`FormCalc.SlowTests.Stmt` and the complex relation dD=0).
Square integrability of the source gives integrability on almost every fibre. -/
def PointProjectContract.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ (β r : ℝ), 0 < β → 0 < r →
    ∀ (Q : Finset (Site R R))
      (U : Config (Site R R) n → FormCalc.Idx (Site R R) n 1 → ℝ),
      Measurable U →
      Measurable (pointProjectionNorm β Q U) ∧
      ∀ η, pointProjectionNorm β Q U η ≤ ‖(FormCalc.boxPair β r Q U η).fst‖

/-- e.point.project, L7575–L7587 and L7993–L8012. Use `FormCalc.NormDual.Stmt`
on the square-integrable restriction of U, at exponent p/2. The measurable
resolvent tests come from `FormCalc.SlowTests.Stmt` and `Bg.FibreField.Stmt`.
`FormCalc.HodgeRestrict.Stmt` supplies conditional energy measurability.
`Bg.CondLawFubini.Stmt` and Cauchy–Schwarz give integrability of the pairings. -/
def PointProjectWeighted.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ (β r p K : ℝ),
    0 < β → 0 < r → 2 < p → 0 ≤ K →
    let μ := torusLaw β R R n
    ∀ (Q : Finset (Site R R))
      (U : Config (Site R R) n → FormCalc.Idx (Site R R) n 1 → ℝ),
      Measurable U → MemLp U 2 μ →
      (∀ v, FormCalc.IsExteriorWeight μ Q (p / 2) v →
        ∀ (V : Config (Site R R) n → FormCalc.Idx (Site R R) n 1 → ℝ)
          (D : Config (Site R R) n → FormCalc.Idx (Site R R) n 2 → ℝ),
          Measurable V → Measurable D →
          (∀ᵐ η ∂μ, FormCalc.IsClass (FormCalc.boxCls β Q V η) (FormCalc.boxArr Q V η) ∧
            FormCalc.IsClass (FormCalc.boxCls β Q D η) (FormCalc.boxArr Q D η) ∧
            WithLp.toLp 2 (FormCalc.boxCls β Q V η, FormCalc.boxCls β Q D η) ∈
              FormCalc.extGraph ℝ (condLaw β Q η) (fun _ => r / β.sqrt) 1) →
          costOneTestNorm β Q V D ≤ 1 → |costBoxPairing β Q v U V| ≤ K) →
      eLpNorm (fun η => ‖(FormCalc.boxPair β r Q U η).fst‖) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal K

/-- e.point.project, L7582–L7587. The averaged copy of a measurable square-integrable
array is measurable and square integrable by `LocHistoryKernels.Stmt`, `LiftHistory.Stmt`
and Jensen. -/
def PointCopyMeasurable.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ) (Agrid : ℕ → ℝ), IsBump φ →
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), LocRegularRules K φ L Agrid A σpoly →
    ∀ (Pcut Dlog H M₀ Pper β : ℝ) (s : StepScales n) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (Jhist j i : ℕ) (T : ℕ → ℕ) [∀ k, NeZero (T k)], i ≤ j →
      LiftRegularHistory (L := L) K H Pcut Dlog A M₀ β Pper s b B Y T T Jhist j →
      let X := rectChain T T
      ∀ q : ℝ, 2 ≤ q →
      ∀ F : X.LocHistory Jhist n → LiftLabel (X.Grp (0 + i)) n → ℝ, X.IsLocFuture i F →
        (∀ a, MemLp (fun h => F h a) (ENNReal.ofReal q)
          (X.locHistoryLaw (n := n) K.grid b β Jhist)) →
        let U := fun η I => X.liftHat K.grid b
          (fun h => costOneAction (X.liftCopy K.grid 0 i) (F h) (h 0) I) η
        Measurable U ∧ MemLp U 2 (torusLaw β (T 0) (T 0) n)

/-- e.point.project, L7582–L7587, the copy case, repaired. The rules, the free tower and the
available prefix are those of `CostLabelOneCopy.Stmt`. Use `PointCopyMeasurable.Stmt`,
`PointProjectWeighted.Stmt` and `PointProjectContract.Stmt` for the two projected norms. -/
def PointProjectCopy.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ) (Agrid : ℕ → ℝ) (Fclass : FormClass), IsBump φ →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), LocRegularRules K φ L Agrid A σpoly →
    ∀ Pcut Dlog H M₀ p : ℝ, 0 < A → 1000 ≤ Pcut → 2 ≤ H → 0 < M₀ → 2 < p →
    ∃ q C P₀ : ℝ, p ≤ q ∧ 0 < C ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (Jhist : ℕ) (T : ℕ → ℕ) [∀ k, NeZero (T k)],
      (∀ k, IsForm Fclass (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree → 0 < β →
      let X := rectChain T T
      ∀ (i j J : ℕ), i ≤ j → B₀ ≤ B J →
        LiftRegularHistory (L := L) K H Pcut Dlog A M₀ β Pper s b B Y T T Jhist j →
        LocMarginAt L s.N j J (T 0) (T 0) (B j) Pper →
        FormCalc.IsCostPast n L β 1 p B J →
      ∀ (o : Site (T 0) (T 0)),
        let Q := square o (L ^ J)
        let w := 10 * L ^ i
        let inner := square (o + ((w : ZMod (T 0)), (w : ZMod (T 0)))) (L ^ J - 2 * w)
        let μ := torusLaw β (T 0) (T 0) n
        let ν := X.locHistoryLaw (n := n) K.grid b β Jhist
        ∀ (F : X.LocHistory Jhist n → LiftLabel (X.Grp (0 + i)) n → ℝ),
          X.IsLocFuture i F →
          (∀ a, MemLp (fun h => F h a) (ENNReal.ofReal q) ν) →
          (∀ a h, F h a ≠ 0 → X.liftResamplingSites K.grid i {a.1} ⊆ inner) →
          let U := fun η I => X.liftHat K.grid b
            (fun h => costOneAction (X.liftCopy K.grid 0 i) (F h) (h 0) I) η
          eLpNorm (pointProjectionNorm β Q U) (ENNReal.ofReal p) μ ≤
            FormCalc.slowNorm β ((L : ℝ) ^ j) Q p U μ ∧
          FormCalc.slowNorm β ((L : ℝ) ^ j) Q p U μ ≤ ENNReal.ofReal
            (C * (L : ℝ) ^ i * (B i / β).sqrt * Bg.MixedNorm.squareNorm ν q (fun a h => F h a))

/-- e.point.project, L7582–L7587, the lift case. Use `CostLabelOneLift.Stmt` with
radius ℓ_j and the collar for all intermediate copies. The expected field is
square integrable by the bounded finite kernels of `LiftProductFamily`,
`LiftHistory.Stmt` and Jensen. Apply `PointProjectWeighted.Stmt` and
`PointProjectContract.Stmt` to the averaged lift. -/
def PointProjectLifted.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ) (Agrid : ℕ → ℝ) (Fclass : FormClass), IsBump φ →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), LocRegularRules K φ L Agrid A σpoly →
    ∀ (d : ℕ → ℕ) (c₀ C₀ : ℝ), 0 < c₀ → c₀ ≤ C₀ →
    ∀ Pcut Dlog H M₀ p : ℝ, 0 < A → 1000 ≤ Pcut → 2 ≤ H → 0 < M₀ → 2 < p →
    ∃ q C Csupp : ℝ, p ≤ q ∧ 0 < C ∧ 1 ≤ Csupp ∧
    ∀ (Jorder : ℕ) (Cjet : ℕ → ℝ), ∃ P₀ : ℝ, 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (Jhist : ℕ) (T : ℕ → ℕ) [∀ k, NeZero (T k)],
      (∀ k, IsForm Fclass (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree → 0 < β →
      let X := rectChain T T
      ∀ (i j J : ℕ), i ≤ j → B₀ ≤ B J →
        LiftRegularHistory (L := L) K H Pcut Dlog A M₀ β Pper s b B Y T T Jhist j →
        LocMarginAt L s.N j J (T 0) (T 0) (B j) Pper →
        FormCalc.IsCostPast n L β 1 p B J →
      ∀ D : ℕ → LiftStepData n L,
      LiftProductFamily D K φ Agrid Fclass σpoly A d c₀ C₀ Jorder j Cjet b κ Cfree →
      ∀ (o : Site (T 0) (T 0)),
        let Q := square o (L ^ J)
        let w := ⌈Csupp * (L : ℝ) ^ i * (1 + Real.log (B i)) ^ 18⌉₊
        let inner := square (o + ((w : ZMod (T 0)), (w : ZMod (T 0)))) (L ^ J - 2 * w)
        let μ := torusLaw β (T 0) (T 0) n
        let ν := X.locHistoryLaw (n := n) K.grid b β Jhist
        ∀ (F : X.LocHistory Jhist n → LiftLabel (X.Grp (0 + i)) n → ℝ),
          X.IsLocFuture i F →
          (∀ a, MemLp (fun h => F h a) (ENNReal.ofReal q) ν) →
          (∀ a h, F h a ≠ 0 → X.liftResamplingSites K.grid i {a.1} ⊆ inner) →
          let U := fun η I => X.liftHat K.grid b
            (fun h => costOneAction (X.liftHistoryProduct D 0 i h) (F h) (h 0) I) η
          Measurable U ∧ MemLp U 2 μ ∧
          eLpNorm (pointProjectionNorm β Q U) (ENNReal.ofReal p) μ ≤
            FormCalc.slowNorm β ((L : ℝ) ^ j) Q p U μ ∧
          FormCalc.slowNorm β ((L : ℝ) ^ j) Q p U μ ≤ ENNReal.ofReal
            (C * (L : ℝ) ^ i * (B i / β).sqrt * Bg.MixedNorm.squareNorm ν q (fun a h => F h a))

/-- e.point.project, L7582–L7587 and L8004–L8012, combine the signed copy increments.
The Lift telescope supplies the literal sum identity for the averaged field and the
one-label estimates for each copy term are `PointProjectCopy.Stmt`. The combination
uses linearity and contraction of the resolvent and Minkowski on the exterior. -/
def PointProjectLift.Stmt : Prop :=
  ∀ (n R N : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ (β r p : ℝ), 0 < β → 0 < r → 2 < p →
    let μ := torusLaw β R R n
    ∀ (Q : Finset (Site R R))
      (U : Config (Site R R) n → FormCalc.Idx (Site R R) n 1 → ℝ)
      (V : Fin N → Config (Site R R) n → FormCalc.Idx (Site R R) n 1 → ℝ),
      (∀ q I, U q I = ∑ j, V j q I) →
      (∀ j, Measurable (V j) ∧
        MemLp (fun q => FormCalc.arr (FormCalc.boxArr Q (V j) q (Q.restrict q)))
          (ENNReal.ofReal p) μ) →
      ∀ A : Fin N → ℝ, (∀ j, 0 ≤ A j ∧
        FormCalc.slowNorm β r Q p (V j) μ ≤ ENNReal.ofReal (A j)) →
      eLpNorm (pointProjectionNorm β Q U) (ENNReal.ofReal p) μ ≤
        FormCalc.slowNorm β r Q p U μ ∧
      FormCalc.slowNorm β r Q p U μ ≤ ENNReal.ofReal (∑ j, A j)

/-- l.point.return, L7522–L7527 and L7589–L7594, the final dual-norm deduction
from `PointWeak.Stmt` and `PointProjectContract.Stmt`. The two terms on the
right are finite moments supplied by `PointProjectCopy.Stmt`, `PointProjectLift.Stmt`
and p.lift.product. `PointDual.Stmt` gives measurability. -/
def PointReturnDual.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ (β p s : ℝ), 0 < β → 2 < p → 0 < s →
    let μ := torusLaw β R R n
    ∀ (Q : Finset (Site R R)) (f e : Config (Site R R) n → ℝ)
      (V : Config (Site R R) n → Site R R → Amb n),
      Measurable f → Measurable e → Measurable V →
      MemLp f 2 μ → MemLp e 2 μ → MemLp V 2 μ →
      PointWeakIdentity β Q μ f e V →
      let U := fun q => FormCalc.oneArr fun x k => V q x k
      let v := fun q => (WithLp.toLp 2 fun _ : Unit => (f q : ℂ) : EuclideanSpace ℂ Unit)
      let e₂ := fun η => eLpNorm (fun q => e (glue Q q η)) 2 (condLaw β Q η)
      eLpNorm (pointDual β s Q v) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (β.sqrt / s) *
          eLpNorm (pointProjectionNorm β Q U) (ENNReal.ofReal p) μ +
            eLpNorm e₂ (ENNReal.ofReal p) μ

/-- l.point.return, L7568–L7573 and L8051–L8055. Pass the accumulated lift error
to its forward average and then its conditional L² norm. The initial Lᵖ moment is
the sum bound obtained from p.lift.product. `LiftHistory.Stmt` and
`Bg.CondLawFubini.Stmt` yield the two applications of conditional Jensen. -/
def PointReturnError.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ (β p : ℝ), 0 < β → 2 ≤ p →
    let μ := torusLaw β R R n
    ∀ (Q : Finset (Site R R)) (E : Config (Site R R) n → ℝ), Measurable E →
      MemLp E (ENNReal.ofReal p) μ →
      eLpNorm (fun η => eLpNorm (fun q => E (glue Q q η)) 2 (condLaw β Q η))
        (ENNReal.ofReal p) μ ≤ eLpNorm E (ENNReal.ofReal p) μ

/-- l.point.return, L7517–L7527 and L7529–L7595. The lifts are chosen by
`LiftFamilyExists.Stmt`. Use the Lift history, l.pin.descent,
p.lift.product, `PointAdjointTelescope.Stmt`, `PointWeak.Stmt` and
`PointReturnDual.Stmt`. The one-label estimate at radius ℓ_j and the trace moments
from `PointProjectLifted.Stmt` give the factor ℓ_i√B_i. The exponent M+2 in the lift
bounds allows summation over depth.
The support uses cyclic lower corners with one extra width to cover the displacement
from cell centres in L7521. The enlarged support still has the margin of L7536–L7538. -/
def PointReturn.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ) (Agrid : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), LocRegularRules K φ L Agrid A σpoly →
    ∀ (Pcut Dlog H M₀ : ℝ), 0 < A → 1000 ≤ Pcut → 2 ≤ H → 0 < M₀ →
    ∀ (p M : ℝ), 2 < p → 0 < M → ∃ C P₀ : ℝ, 0 < C ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (T : ℕ → ℕ) [∀ k, NeZero (T k)] (J j i : ℕ) (_ : i < j) (_ : j < J),
      (∀ k, IsForm F (κ k)) → SpinActionInput K s F κ σpoly A β b Y → IsFreeTower K.grid κ Cfree →
      LiftRegularHistory (L := L) K H Pcut Dlog A M₀ β Pper s b B Y T T J j →
      LocMarginAt L s.N j J (T 0) (T 0) (B j) Pper → B₀ ≤ B J →
      let X := rectChain T T
      let ν := X.locHistoryLaw (n := n) K.grid b β J
      let μ := torusLaw β (T 0) (T 0) n
      let Q := square (0 : Site (T 0) (T 0)) (L ^ J)
      let Qmid := pointMiddle (0 : Site (T 0) (T 0)) (L ^ J)
      ∀ (U : X.LocHistory J n → X.Grp i → Amb n) (f : X.LocHistory J n → ℝ)
        (u : X.Grp i → ℝ),
      X.IsLocFuture i U → X.IsLocFuture i f → MemLp f 2 ν →
      (∀ h y, ‖U h y‖ ≤ u y) →
      (∀ y, u y ≠ 0 →
        ∃ z ∈ Qmid, siteMaxDist
          ((X.per 0).proj ((L ^ i : ℤ) • (X.per i).lift y)) z ≤ 11 * L ^ i * spinRadius 1 (b i)) →
      (∀ᵐ h ∂ν, SpinWeakDivergence (pointInputLaw X K.grid b β i h)
        (fun q => U (Function.update h ⟨i, by omega⟩ q))
        (fun q => f (Function.update h ⟨i, by omega⟩ q))) →
      ∀ d : ℝ, 0 < d →
        let V := fun q => (WithLp.toLp 2 fun _ : Unit =>
          (X.liftHat K.grid b f q : ℂ) : EuclideanSpace ℂ Unit)
        eLpNorm (pointDual β d Q V) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
          (C * ((L : ℝ) ^ i * (B i).sqrt / d * (∑ y, (u y) ^ 2).sqrt +
            (B i) ^ (-M) * ∑ y, |u y|))

end SigmaModel
