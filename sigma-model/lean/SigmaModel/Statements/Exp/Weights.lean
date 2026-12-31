module

public import SigmaModel.Defs.Exp.Opened
public import SigmaModel.Statements.Exp.Main

/-!
# Integrals of connected selections (paper, L1488-L1513, L1553-L1577, L1660-L1676)

The parts of l.exp.weights which need the measure: the compulsory factor (`MarkedBound`), the
density at fixed physical spins (`DensityTransfer`, p.exp.product/density), simultaneous failures
(`FailureBound`), and the passage from exponents to integrated products (`SelectionIntegral`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

/-- Values of compulsory factors (l.exp.weights/compulsory, L1566–L1577).
Uses `EnergyLowerAt`, `SquareError` and `WindowLogDet`.
The graph-chart Jacobian adds `O_L(j M² u²)` to the exponent at L1574. -/
def MarkedValue.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ K _ _ _ X =>
      ∀ (s : StepState n G G') (act : Finset (EdgeOf G))
      (A : G' → Option Lattice), (∀ Y k, A Y = some k → k ∈ X.g.block) → X.IsPlaced s →
      X.IsGoodAtMarks s → (hasOutput s.m → ∀ k ∈ s.m, X.IsTested s (X.supp (StepOn.markLabel k))) →
        |X.marked s act A| ≤ Real.exp (-X.p ^ 2 / K * s.m.card)

/-- Jets of compulsory factors without output marks (l.exp.weights/compulsory, L1566–L1577).
The input spins are held fixed. Use `MarkedValue` and the jet bounds of the local exponents. -/
def MarkedJet.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ K _ _ _ X =>
      ∀ (s : StepState n G G') (act : Finset (EdgeOf G))
      (A : G' → Option Lattice), (∀ Y k, A Y = some k → k ∈ X.g.block) → X.IsPlaced s →
      X.IsGoodAtMarks s → (hasOutput s.m → ∀ k ∈ s.m, X.IsTested s (X.supp (StepOn.markLabel k))) →
        ¬ hasOutput s.m → JetAt 8 X.u' (fun V => X.marked { s with V := V } act A) s.V
          (Real.exp (-X.p ^ 2 / K * s.m.card))

/-- The value and smooth estimates for compulsory factors (l.exp.weights, L1566–L1577). -/
def MarkedBound.Stmt : Prop :=
  MarkedValue.Stmt ∧ MarkedJet.Stmt

theorem markedBound (hv : MarkedValue.Stmt) (hj : MarkedJet.Stmt) : MarkedBound.Stmt :=
  ⟨hv, hj⟩

open Classical in
/-- Smoothness of the moving marginal integral (p.exp.product/density, L1487–L1491,
L1507–L1514). The input reads the finite set `I ∪ fixed` and the output reads `B`.
On a slightly larger graph chart, Gaussian domination gives `Bg.ParametricIntegralJet`
for fields restricted to this finite region. -/
def DensityTransferSmooth.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ _ _ r _ _ X => ∀ (B : Finset G') (μ : Finset (Mark G G'))
      (η : Config (X.fixed B μ) n) (I₀ I : Finset G) (Ψ : Config G' n → Config G n → 𝕜)
      (V : Config G' n),
      let Good := fun V' : Config G' n => ∀ x ∈ I,
        wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x} ⊆ B ∧
          X.IsGood ⟨B, μ, V', fun y => X.parent V' y⟩ (wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x})
      let F := fun (j : ℕ) (A : Fin j → G' → Skew n) (V' : Config G' n) (q : Config G n)
          (z : Fin j → ℝ) =>
        Ψ (rotateSpins A z V') (X.moveInput (I₀ ∪ X.fixed B μ) A z q)
      let Unit := fun (j : ℕ) (A : Fin j → G' → Skew n) => ∀ i y v,
        ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖
      let D := fun (j : ℕ) (A : Fin j → G' → Skew n) (V' : Config G' n) (q : Config G n) =>
        ‖iteratedFDeriv ℝ j (F j A V' q) 0 fun i => Pi.single i 1‖
      I₀ ⊆ I → I ⊆ X.free B μ → Good V →
      (∀ q, DependsOn (fun V' => Ψ V' q) (B : Set G')) →
      Measurable (fun p : Config G' n × Config G n => Ψ p.1 p.2) →
      (∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B μ : Finset G) : Set G)) →
      (∀ V' q, Ψ V' q ≠ 0 → ∀ x ∈ I₀, X.turnSq V' q x ≤ (3 * X.Kc * X.u) ^ 2) →
      (∀ V', Good V' → ∀ q j A, ContDiffAt ℝ r (F j A V' q) 0) →
      (∃ C, ∀ V', Good V' → ∀ q, ∀ j ≤ r, ∀ A, Unit j A → D j A V' q ≤ C) →
        ∀ j (A : Fin j → G' → Skew n),
          ContDiffAt ℝ r (fun z : Fin j → ℝ =>
            let V' := rotateSpins A z V
            ∫ Z, Ψ V' (X.sample B μ V' η Z) ∂X.noise n B μ) 0

open Classical in
/-- **Derivatives of the Gaussian integral at fixed physical spins** (p.exp.product/density,
L1487-L1499, proof L1509-L1513). `Ψ` depends on the output and on the input spins at the fixed sites
and at `I`; at `I₀ ⊆ I` it vanishes unless the free spin is within `3 K_L u` of its parent. The
spins on `I₀` and the fixed spins are held, the other spins of `I` turn with their parents. If the
derivatives of `Ψ` along this motion are bounded, and bounded by `Φ` at the output `V`, the integral
has the relative-density jet bound. Smoothness is furnished by `DensityTransferSmooth`.
`Y_x = Π_{T_x} Z_x`. Uses `CentreBounds`, `WindowBounds`, `Bg.ParametricIntegralJet`,
`Bg.JetNormMatrixLogDet`. -/
def DensityTransferBound.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ m K r _ _ X => ∀ (B : Finset G') (μ : Finset (Mark G G'))
      (η : Config (X.fixed B μ) n) (I₀ I : Finset G) (Ψ : Config G' n → Config G n → 𝕜)
      (Φ : (X.free B μ × Fin n → ℝ) → ℝ) (V : Config G' n),
      let Good := fun V' : Config G' n => ∀ x ∈ I,
        wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x} ⊆ B ∧
          X.IsGood ⟨B, μ, V', fun y => X.parent V' y⟩ (wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x})
      let F := fun (j : ℕ) (A : Fin j → G' → Skew n) (V' : Config G' n) (q : Config G n)
          (z : Fin j → ℝ) =>
        Ψ (rotateSpins A z V') (X.moveInput (I₀ ∪ X.fixed B μ) A z q)
      let Unit := fun (j : ℕ) (A : Fin j → G' → Skew n) => ∀ i y v,
        ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖
      let D := fun (j : ℕ) (A : Fin j → G' → Skew n) (V' : Config G' n) (q : Config G n) =>
        ‖iteratedFDeriv ℝ j (F j A V' q) 0 fun i => Pi.single i 1‖
      let Y := fun Z : X.free B μ × Fin n → ℝ => ∑ x : X.free B μ, if x.1 ∈ I then
        ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x, i))‖ ^ 2 else 0
      I₀ ⊆ I → I ⊆ X.free B μ → Good V →
      (∀ q, DependsOn (fun V' => Ψ V' q) (B : Set G')) →
      Measurable (fun p : Config G' n × Config G n => Ψ p.1 p.2) →
      (∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B μ : Finset G) : Set G)) →
      (∀ V' q, Ψ V' q ≠ 0 → ∀ x ∈ I₀, X.turnSq V' q x ≤ (3 * X.Kc * X.u) ^ 2) →
      (∀ V', Good V' → ∀ q j A, ContDiffAt ℝ r (F j A V' q) 0) →
      (∃ C, ∀ V', Good V' → ∀ q, ∀ j ≤ r, ∀ A, Unit j A → D j A V' q ≤ C) →
      (∀ Z, ∀ j ≤ r, ∀ A, Unit j A → D j A V (X.sample B μ V η Z) ≤ Φ Z) →
      Integrable (fun Z => Φ Z * (1 + Y Z) ^ m) (X.noise n B μ) →
        ∀ j ≤ r, ∀ A, Unit j A →
          ‖iteratedFDeriv ℝ j (fun z : Fin j → ℝ =>
            let V' := rotateSpins A z V
            ∫ Z, Ψ V' (X.sample B μ V' η Z) ∂X.noise n B μ) 0 (fun i => Pi.single i 1)‖ ≤
            K * (X.big + I.card) ^ m * ∫ Z, Φ Z * (1 + Y Z) ^ m ∂X.noise n B μ

/-- The two conclusions of p.exp.product/density (L1487–L1491, L1507–L1514). -/
def DensityTransfer.Stmt : Prop :=
  DensityTransferSmooth.Stmt ∧ DensityTransferBound.Stmt

theorem densityTransfer (hs : DensityTransferSmooth.Stmt) (hb : DensityTransferBound.Stmt) :
    DensityTransfer.Stmt :=
  ⟨hs, hb⟩

open Classical in
/-- **Simultaneous failures** (l.exp.weights/differences, L1569-L1578): the probability that all
differences in `J` occur is at most `e^{-c_L p² |J|}`, also with a polynomial weight. Each failure
has a site with `|Y_x| ≥ c_L p` by `Margins`, and a site belongs to at most six differences. The
lower threshold for `L` is common to all moment orders `e`. Uses `Margins`, `WindowBounds`,
`Bg.GaussianExponentialMoment`. -/
def FailureBound.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForStepsForAccuracy n Cl fun e {_} _ {G G'} _ _ m K _ _ _ X =>
    ∀ (B : Finset G') (μ : Finset (Mark G G'))
      (V : Config G' n) (η : Config (X.fixed B μ) n) (I : Finset G) (J : Finset (StepLabel G G')),
      (∀ l ∈ J, X.supp l ⊆ B ∧ X.IsGood ⟨B, μ, V, fun x => X.parent V x⟩ (X.supp l)) →
        let Y := fun Z : X.free B μ × Fin n → ℝ => ∑ x : X.free B μ, if x.1 ∈ I then
          ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x, i))‖ ^ 2 else 0
        MeasurableSet {Z | ∀ l ∈ J, X.Fails ⟨B, μ, V, X.sample B μ V η Z⟩ l} ∧
        ∫⁻ Z in {Z | ∀ l ∈ J, X.Fails ⟨B, μ, V, X.sample B μ V η Z⟩ l},
            ENNReal.ofReal ((1 + Y Z) ^ e) ∂X.noise n B μ ≤
          ENNReal.ofReal (K * (1 + I.card) ^ m * Real.exp (-X.p ^ 2 / K * J.card))

/-- The exponent and old-label inputs for the integrated selection bound (L1660–L1676). -/
def SelectionIntegralEstimate
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      (X : StepOn 𝕜 n G G') → ℕ → ℕ → ℝ → (StepLabel G G' → ℝ) → Prop) : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ m K r _ _ X => ∀ (w : TermKind → G' → Finset G' → ℝ)
      (N : Finset G → Finset (EdgeOf G) → ℝ), (∀ κ, X.KindBound r κ (w κ)) →
        (∀ κ o P, w κ o P ≤ 1) →
      (∀ P J, 0 ≤ N P J) → (∀ P J q, ‖X.K P J q‖ ≤ N P J) →
      (∀ P J, N P J ≠ 0 → X.T'.Connected (X.supp (.old P J))) →
        Q X r m K (labelBound K X.p w N)

/-- Integrated bounds with no output marks (l.exp.weights, L1547–L1552, L1660–L1676).
Uses `DensityTransfer`, `MarkedBound`, `FailureBound` and `LoadSize` on the smooth extension. -/
def SelectionIntegralBase.Stmt : Prop :=
  SelectionIntegralEstimate fun X r m K a =>
    (∀ C, X.selections.IsBase C → ∀ V, (∀ f ∈ X.selections.graph X.T' C,
        ‖X.T'.diff V f‖ < 4 * X.u') →
      ∀ j (A : Fin j → _ → Skew _), ContDiffAt ℝ r
        (fun z => X.selections.weight C (rotateSpins A z V)) 0) ∧
    ∀ C, X.selections.IsBase C → ∀ o ∈ X.selections.support C,
      X.T'.JetLe r X.u' o (X.selections.graph X.T' C) (X.selections.weight C)
        (K * (X.big + ∑ l ∈ C, (X.T'.load X.M' (X.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l)

/-- Integrated bounds with output marks (l.exp.weights, L1553, L1660–L1676).
Uses `MarkedBound` and `FailureBound` with the tested value of the selection. -/
def SelectionIntegralMember.Stmt : Prop :=
  SelectionIntegralEstimate fun X _ m K a =>
    ∀ C, X.selections.IsMember C → ∀ V, X.selections.test X.T' X.u' V C →
      ‖X.selections.weight C V‖ ≤
        K * (X.big + ∑ l ∈ C, (X.T'.load X.M' (X.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l

/-- **From exponents to integrated products** (l.exp.weights, L1660-L1676): if every kind of
exponents has a bound `w ≤ 1` and the old weights have bounds `N`, the bounds `labelBound` of the
factors satisfy `Selections.HasBounds`, with one polynomial for each selection. `K` in `labelBound`
and in the bound is the same constant. The product rule over many factors and cutoffs gives a power
of the total load. Uses `MarkedBound`, `DensityTransfer`, `FailureBound`, `LoadSize`,
`SingleLabels`. -/
def SelectionIntegral.Stmt : Prop :=
  SelectionIntegralEstimate fun X r m K a =>
    X.selections.HasBounds X.T' X.u' r X.M' K X.big m a

end SigmaModel

