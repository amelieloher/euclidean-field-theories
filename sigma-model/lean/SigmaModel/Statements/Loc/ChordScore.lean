module

public import SigmaModel.Statements.Loc.Chords
public import SigmaModel.Statements.Bg.Gauss.SphereChart

/-! u.s89.score (L3039-L3076), u.s89.free-moment (L3078-L3089). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- Integrated one-component score on the positive chart. `LocDerivativeNear.AtExponent`,
`LocSmoothSiteSum.Stmt`, `NormalEquations.Stmt`, and `Bg.SphereGraphChart.Stmt`
supply the local action, anchor bound, square completion and area Jacobian, respectively.
`StepGeometry.IsValid.root` identifies the edge-kernel form on squares. Apply
`FreeKernelFold.Stmt` to `IsFreeTower` and periodize the resulting form on the rectangle.
A measurable good set from local chords and observation tails precedes the directions.
The history of length `J` uses the prefix of length `J` (see `LocChordScales`).
The constants are uniform in `H` (L2723). -/
def LocChordScore.AtExponent (D : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (L : ℕ) [NeZero L], 2 ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σ : ℕ → ℕ → ℝ)
      (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
    LocRegularRules K φ L A C_L σ → (∀ k, IsForm F (κ k)) →
    κ 0 = laplaceForm → IsFreeTower K.grid κ C →
    ∃ E : ℕ,
    ∀ P Dlog Cstrength : ℝ, 1000 ≤ P → 0 ≤ Cstrength →
    ∃ c Kc b₀ : ℝ, 0 < c ∧ 1 ≤ Kc ∧ 1 < b₀ ∧ ∀ H : ℝ, 2 ≤ H →
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (J : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
    LocChordScales s L P Dlog H Cstrength β b B →
    let X := rectChain t w
    X.IsAdmitted K.grid s C_L J → K.IsAvailable s β b Y J X →
    ∀ i : Fin J, LocDerivativeSides D (t i) (w i) (b i) → b₀ ≤ b i →
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    ∀ (x : X.Grp i) (y : Option (X.Grp i)),
    (∀ j, y = some j → (X.per i.val).Adj x j) →
    let pole : X.LocHistory J n → Sph n :=
      fun q => q i.succ ((X.per i.val).blockOf (K.grid i) (X.per (i.val + 1)) x)
    let s₀ := Real.log (b i)
    ∃ good : Set (X.LocHistory J n), MeasurableSet good ∧
      μ goodᶜ ≤ ENNReal.ofReal (Kc * Real.exp (-c * s₀ ^ 12)) ∧
      ∀ q ∈ good,
        (∀ j, ((X.per i.val).graphDist x j : ℝ) ≤ 2 * s₀ ^ 14 →
          0 < inner ℝ (pole q : Amb n) (q i.castSucc j : Amb n) ∧
          ‖Real.sqrt (b i) • Bg.spinProj (pole q : Amb n) (q i.castSucc j : Amb n)‖ ≤
            Kc * s₀ ^ 30) ∧
        ∀ d : Amb n, inner ℝ (pole q : Amb n) d = 0 → ‖d‖ ≤ 1 →
        let v := locScoreDirection (C i) i.val x y (s₀ ^ 14) d
        let z := locFreeResidual (X := X) K.grid b (C i) i.val x y (q i.castSucc) (q i.succ)
        |locConditionalScore K.grid b β i.val (pole q) v (q i.castSucc) (q i.succ) -
          inner ℝ d z| ≤ Kc * (b i)⁻¹ * s₀ ^ E

/-- Conditional integration by parts gives the free-residual moment at each step.
The chart cutoff is supported where the score has the pointwise polynomial bounds from
`LocBlockDerivative.Stmt` and `LocActionDerivative.Stmt`. The reverse law on the full
future is `LocHistoryKernels.Stmt`; this makes all weighted integrals ordinary integrals.
The edge-kernel and form relation and the prefix at `J` are as in
`LocChordScore.AtExponent`. The constants are uniform in `H` (L2723). -/
def LocFreeMoment.AtExponent (D : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (L : ℕ) [NeZero L], 2 ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σ : ℕ → ℕ → ℝ)
      (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
    LocRegularRules K φ L A C_L σ → (∀ k, IsForm F (κ k)) →
    κ 0 = laplaceForm → IsFreeTower K.grid κ C →
    ∀ P Dlog Cstrength : ℝ, 1000 ≤ P → 0 ≤ Cstrength →
    ∃ c Kc b₀ : ℝ, 0 < c ∧ 1 ≤ Kc ∧ 1 < b₀ ∧ ∀ H : ℝ, 2 ≤ H →
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (J : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
    LocChordScales s L P Dlog H Cstrength β b B →
    let X := rectChain t w
    X.IsAdmitted K.grid s C_L J → K.IsAvailable s β b Y J X →
    ∀ i : Fin J, LocDerivativeSides D (t i) (w i) (b i) → b₀ ≤ b i →
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    ∀ (x : X.Grp i) (y : Option (X.Grp i)),
    (∀ j, y = some j → (X.per i.val).Adj x j) →
    let pole : X.LocHistory J n → Sph n :=
      fun q => q i.succ ((X.per i.val).blockOf (K.grid i) (X.per (i.val + 1)) x)
    let s₀ := Real.log (b i)
    ∀ d : Sph n → Amb n, Measurable d →
    (∀ e : Sph n, inner ℝ (e : Amb n) (d e) = 0 ∧ ‖d e‖ ≤ 1) →
    ∀ W : X.LocHistory J n → ℝ, X.IsLocFuture (i.val + 1) W → MemLp W 2 μ →
    (∀ᵐ q ∂μ, 0 ≤ W q) →
    ∀ p : ℕ, Even p → 2 ≤ p → (p : ℝ) ≤ 2 * s₀ ^ (3 / 2 : ℝ) →
    let Z := fun q : X.LocHistory J n =>
      inner ℝ (d (pole q))
        (locFreeResidual (X := X) K.grid b (C i) i.val x y (q i.castSucc) (q i.succ))
    locMoment μ p W Z ≤
      ENNReal.ofReal (Kc * Real.sqrt p) * locMoment μ p W (fun _ => 1) +
      ENNReal.ofReal (Kc * Real.exp (-c * s₀ ^ 8 / p)) * eLpNorm W 2 μ ^ (p : ℝ)⁻¹

/-- Score with a fixed side exponent, chosen before the other parameters. -/
def LocChordScore.Stmt : Prop := ∃ D : ℕ, 1 ≤ D ∧ LocChordScore.AtExponent D

/-- Free-residual estimate with a fixed side exponent. -/
def LocFreeMoment.Stmt : Prop := ∃ D : ℕ, 1 ≤ D ∧ LocFreeMoment.AtExponent D

end SigmaModel


