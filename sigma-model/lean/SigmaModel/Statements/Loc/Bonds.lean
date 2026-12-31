module

public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Statements.Loc.Tiles
public import SigmaModel.Statements.Loc.Density

/-! u.s89.rough (L2789-L2797), e.loc.bonds (L2770-L2776, L2799-L2805),
e.loc.tail (L2808-L2812). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- Scalar scale assumptions used in the rough density estimate and in the tail comparison. -/
def LocScaleRange (n L : ℕ) (P D : ℝ) (s : StepScales n) (i : ℕ) (b : ℝ) : Prop :=
  s.L = L ∧ s.P = P ∧ s.D = D ∧ 2 ≤ s.H ∧ i ≤ s.N ∧ s.InRange i b

/-- Rough exponential moment over every bond (L2789-L2797).
The pointwise regular density supplies the partition lower bound in one cap
and the majorant of `Ξ` by its absolute cover budget. On the bare level the actual
torus energy is used, as in L2767. All measures and integrands are measurable on finite products. -/
def LocRoughMoment.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (K : StepRules) (C_L : ℝ) (σ : ℕ → ℕ → ℝ),
    K.geom.IsValid φ L C_L → K.geom.c₀ ≤ 1 → (∀ i, CoefBound (K.poly i) σ C_L) →
    ∀ P D : ℝ, 1000 ≤ P → ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (i : ℕ) (X : TorusChain), X.IsCompatible K.grid i →
    (∀ k < i, (K.grid k).IsRegular A ∧ 0 < b k) →
    b 0 = β → LocScaleRange n L P D s i (b i) →
    b₀ ≤ b i → (i = 0 ∨ K.IsAvailable s β b Y i X) →
    let T := X.per i
    let μ := X.locMarginal (n := n) K.grid b β i
    ∫ q, Real.exp (b i * ∑ e : EdgeOf (X.Grp i),
        surrogate K.geom.c₀ K.geom.dStar (s.u i) ‖T.diff q e‖) ∂μ ≤
      Real.exp (C * Fintype.card (X.Grp i) * Real.log (b i))

/-- The subset exponential moment at half the rough coefficient, via
`LocObservationReflection.Stmt` and `LocChessboardLaw.Stmt` on tiles of side two.
The empty set is included. At level zero the bare law needs no regular prefix.
The chord is continuous and each branch of `surrogate` is measurable. -/
def LocBondMoment.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (K : StepRules) (C_L : ℝ) (σ : ℕ → ℕ → ℝ),
    (ordinaryGrid φ L).IsRegular A → K.grid = (fun _ => ordinaryGrid φ L) →
    K.geom.IsValid φ L C_L → K.geom.c₀ ≤ 1 → (∀ i, CoefBound (K.poly i) σ C_L) →
    ∀ P D : ℝ, 1000 ≤ P → ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (i t w : ℕ) [NeZero t] [NeZero w], b 0 = β → (∀ k < i, 0 < b k) →
    LocScaleRange n L P D s i (b i) → b₀ ≤ b i → 4 ∣ t → 4 ∣ w →
    let X := rectChain (towerSide L t i) (towerSide L w i)
    (i = 0 ∨ K.IsAvailable s β b Y i X) →
    let T := X.per i
    let μ := X.locMarginal (n := n) K.grid b β i
    ∀ I : Finset (EdgeOf (X.Grp i)),
    ∫ q, Real.exp (b i / 2 * ∑ e ∈ I,
        surrogate K.geom.c₀ K.geom.dStar (s.u i) ‖T.diff q e‖) ∂μ ≤
      Real.exp (C * I.card * Real.log (b i))

/-- Strict long-chord events, including all bonds in an empty list (L2808-L2812).
Markov applied to `LocBondMoment.Stmt` gives both bounds. The events are finite intersections
of inverse images of open intervals under continuous chords. In a history of length `J`,
use the prefix at `J` from `∀ j ≤ s.N, K.HasPrefix s C β b Y j`, then restrict to `i`. -/
def LocBondTail.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (K : StepRules) (C_L : ℝ) (σ : ℕ → ℕ → ℝ),
    (ordinaryGrid φ L).IsRegular A → K.grid = (fun _ => ordinaryGrid φ L) →
    K.geom.IsValid φ L C_L → K.geom.c₀ ≤ 1 → (∀ i, CoefBound (K.poly i) σ C_L) →
    ∀ P D : ℝ, 1000 ≤ P → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
    ∃ cε b₀ : ℝ, 0 < cε ∧ 1 < b₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (i t w : ℕ) [NeZero t] [NeZero w], b 0 = β → (∀ k < i, 0 < b k) →
    LocScaleRange n L P D s i (b i) → b₀ ≤ b i → 4 ∣ t → 4 ∣ w →
    let X := rectChain (towerSide L t i) (towerSide L w i)
    (i = 0 ∨ K.IsAvailable s β b Y i X) →
    let T := X.per i
    let μ := X.locMarginal (n := n) K.grid b β i
    let logb := Real.log (b i)
    ∀ I : Finset (EdgeOf (X.Grp i)),
      μ {q | ∀ e ∈ I, (Real.sqrt (b i))⁻¹ * logb ^ 8 < ‖T.diff q e‖} ≤
        ENNReal.ofReal (Real.exp (-c * I.card * logb ^ 16)) ∧
      μ {q | ∀ e ∈ I, ε * s.u i < ‖T.diff q e‖} ≤
        ENNReal.ofReal (Real.exp (-cε * I.card * logb ^ (2 * P)))

end SigmaModel
