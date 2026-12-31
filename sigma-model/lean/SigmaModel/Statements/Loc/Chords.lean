module

public import SigmaModel.Defs.Loc.Chords
public import SigmaModel.Statements.Loc.Derivatives

/-! l.loc.chords (L3024-L3034, L3036-L3109), u.s89.score (L3039-L3076),
u.s89.free-moment (L3078-L3089). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- Strength inputs to the chord estimate. The comparisons of (b_k) and (B_k) come from
Theorem B and the scale part of the step theorem. The periods and their observations are
supplied separately by `X.IsAdmitted` and `StepRules.IsAvailable`. A history of
length `J` uses the prefix of length `J` from `∀ j ≤ s.N, K.HasPrefix s C β b Y j`. -/
def LocChordScales {n : ℕ} (s : StepScales n) (L : ℕ) (P Dlog H C β : ℝ)
    (b B : ℕ → ℝ) : Prop :=
  s = ⟨L, H, P, Dlog, gridTop n L H β⟩ ∧ H ≤ β ∧ b 0 = β ∧
  ∀ k ≤ s.N, s.InRange k (b k) ∧ IsRemaining n β ((L : ℝ) ^ k) (B k) ∧
    |b k - B k| ≤ C

/-- One step of the iteration (L3090-L3100). Pointwise score and free-residual moments are
internal inputs. `LocDerivativeNear.AtExponent` supplies the good charts and
`LocHistoryKernels.Stmt` supplies integration against future weights.
The contraction factor is independent of the moment and of the stiffness ratio.
The score uses `StepGeometry.IsValid.root` with `FreeKernelFold.Stmt` for the `IsFreeTower`
forms. The constants are uniform in `H` (L2723). -/
def LocChordRecurrence.AtExponent (D : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass), ∃ L₀ : ℕ,
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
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
    ∀ (W : X.LocHistory J n → ℝ), X.IsLocFuture (i.val + 1) W → MemLp W 2 μ →
    (∀ᵐ q ∂μ, 0 ≤ W q) →
    ∀ p : ℕ, Even p → 2 ≤ p → (p : ℝ) ≤ 2 * Real.log (b i) ^ (3 / 2 : ℝ) →
    let m := locMoment μ (p : ℝ) W (fun _ => 1)
    let ε := ENNReal.ofReal (Kc * Real.exp (-c * Real.log (b i) ^ 8 / p)) *
      eLpNorm W 2 μ ^ (p : ℝ)⁻¹
    let next := ⨆ e, locMoment μ (p : ℝ) W (locSpatialChord b i.succ e)
    (∀ e : EdgeOf (X.Grp i), locMoment μ (p : ℝ) W (locChord K.grid b i (.inl e)) ≤
      ENNReal.ofReal (Kc * Real.sqrt p) * m + ε + (1 / 2 : ℝ≥0∞) * next) ∧
    ∀ x : X.Grp i, locMoment μ (p : ℝ) W (locChord K.grid b i (.inr x)) ≤
      ENNReal.ofReal (Kc * Real.sqrt p) * m + ε + ENNReal.ofReal Kc * next

/-- The weighted clause of l.loc.chords. The side assumptions through the lag are exactly the
part of `LocPrefixExtension.Stmt` needed for `LocDerivativeNear.AtExponent`.
`LocChordRecurrence.AtExponent`, `LocBondTail.Stmt` and finite geometric summation give the
bound. All weighted moments are nonnegative integrals, and `MemLp` gives the finite error term.
The edge-kernel and form relation is supplied as in `LocChordRecurrence.AtExponent`, with
constants uniform in `H` (L2723). -/
def LocWeightedChords.AtExponent (D : ℕ) (staged : Bool := false) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass), ∃ L₀ : ℕ,
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σ : ℕ → ℕ → ℝ)
      (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
    LocRegularRules K φ L A C_L σ → (∀ k, IsForm F (κ k)) →
    κ 0 = laplaceForm → IsFreeTower K.grid κ C →
    ∀ P Dlog Cstrength : ℝ, 1000 ≤ P → 0 ≤ Cstrength →
    ∀ C₁ : ℝ, 8 / Real.log 2 < C₁ →
    ∃ c Kc b₀ : ℝ, 0 < c ∧ 1 ≤ Kc ∧ 1 < b₀ ∧ ∀ H : ℝ, 2 ≤ H →
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (J : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
    LocChordScales s L P Dlog H Cstrength β b B →
    let X := rectChain t w
    X.IsAdmitted K.grid s C_L J → K.IsAvailable s β b Y J X →
    ∀ i : Fin J, b₀ ≤ b i →
    let h := locLag C₁ (b i)
    1 ≤ h → i.val + h ≤ J →
    (∀ k, i.val ≤ k → k ≤ i.val + h → LocDerivativeSides D (t k) (w k) (b k)) →
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    ∀ (W : X.LocHistory J n → ℝ), X.IsLocFuture (i.val + h) W → MemLp W 2 μ →
    (∀ᵐ q ∂μ, 0 ≤ W q) →
    ∀ p : ℕ, Even p → 2 ≤ p → (p : ℝ) ≤ Real.log (b i) ^ (3 / 2 : ℝ) →
    let budget := ENNReal.ofReal (Kc * Real.sqrt p) * locMoment μ (p : ℝ) W (fun _ => 1) +
      ENNReal.ofReal (Kc * Real.exp (-c * Real.log (b i) ^ 8 / p)) *
        eLpNorm W 2 μ ^ (p : ℝ)⁻¹
    let moment := fun e : LocChord X i => locMoment μ (p : ℝ) W (locChord K.grid b i e)
    if staged then
      let d := fun k : ℕ =>
        if hk : i.val + k ≤ J then
          let j : Fin (J + 1) := ⟨i.val + k, Nat.lt_succ_of_le hk⟩
          ⨆ e, locMoment μ (p : ℝ) W (locSpatialChord b j e)
        else 0
      (∀ e, moment e ≤ budget + ENNReal.ofReal Kc * d 1) ∧
      (∀ k, 1 ≤ k → k < h → d k ≤ budget + (1 / 2 : ℝ≥0∞) * d (k + 1)) ∧
      (1 / 2 : ℝ≥0∞) ^ (h - 1) * d h ≤ budget
    else
      ∀ e, moment e ≤ budget

/-- The pointwise recurrence with its terminal estimate on one history (L3097-L3104).
`LocChordRecurrence.AtExponent` and `LocBondTail.Stmt` supply the intermediate and terminal
bounds. This preparation also uses comparability of the logarithms over the lag. -/
def LocChordWindow.Stmt : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ LocWeightedChords.AtExponent D true

/-- The two consequences at L3032-L3033, stated for a real nonnegative observable with the
moment inequality (L3108). This applies to every scaled bond or parent chord. Nonnegative
integrals carry the moments and the event is measurable by the measurability of `Y`. -/
def LocChordConsequences.Stmt : Prop :=
  ∀ c C : ℝ, 0 < c → 1 ≤ C → ∃ c' C' b₀ : ℝ, 0 < c' ∧ 0 < C' ∧ 1 < b₀ ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (b : ℝ) (Y : Ω → ℝ), b₀ ≤ b → Measurable Y →
      (∀ p : ℕ, Even p → 2 ≤ p → (p : ℝ) ≤ Real.log b ^ (3 / 2 : ℝ) →
        locMoment μ p (fun _ => 1) Y ≤
          ENNReal.ofReal (C * Real.sqrt p + C * Real.exp (-c * Real.log b ^ 8 / p))) →
      μ {q | Real.log b / 3 < |Y q|} ≤
        ENNReal.ofReal (C' * Real.exp (-c' * Real.log b ^ (3 / 2 : ℝ)))) ∧
    ∀ a : ℝ, 1 ≤ a → ∃ cₐ Cₐ bₐ : ℝ, 0 < cₐ ∧ 0 < Cₐ ∧ 1 < bₐ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (b : ℝ) (W Y : Ω → ℝ), bₐ ≤ b → Measurable Y → MemLp W 2 μ →
      (∀ p : ℕ, Even p → 2 ≤ p → (p : ℝ) ≤ Real.log b ^ (3 / 2 : ℝ) →
        locMoment μ p W Y ≤
          ENNReal.ofReal (C * Real.sqrt p) * locMoment μ p W (fun _ => 1) +
          ENNReal.ofReal (C * Real.exp (-c * Real.log b ^ 8 / p)) *
            eLpNorm W 2 μ ^ (p : ℝ)⁻¹) →
      (∫⁻ q, ENNReal.ofReal (W q) * ENNReal.ofReal |Y q| ^ a ∂μ) ≤
        ENNReal.ofReal Cₐ * (∫⁻ q, ENNReal.ofReal (W q) ∂μ) +
        ENNReal.ofReal (Cₐ * Real.exp (-cₐ * Real.log b ^ 5)) * eLpNorm W 2 μ

/-- The weighted bound and its tail and fixed-order consequences (L3027-L3034). -/
def LocChords.Stmt : Prop :=
  (∃ D : ℕ, 1 ≤ D ∧ LocWeightedChords.AtExponent D) ∧ LocChordConsequences.Stmt

end SigmaModel


