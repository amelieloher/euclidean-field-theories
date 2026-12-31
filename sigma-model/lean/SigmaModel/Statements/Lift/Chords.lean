module

public import SigmaModel.Defs.Lift.Chords
public import SigmaModel.Statements.Lift.History

/-!
# Exact cutoff and chord tests

x.s1011.chords, L3986 and L4382; p.lift.one/construct and p.lift.one/error,
L4020 and L4058–L4063. Inputs: the two-level version of `locChord` and
`Bg.RescaledCutoff`. The tests are finite products of continuous functions.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- x.s1011.chords, L3986 and L4382. The clipped weight is at least one,
and a nonzero cutoff lies in the open parent chart when `2 g s < 1`.
The good set can be used as a measurable event under the history law. -/
def LiftChords.Stmt : Prop :=
  ∀ {n : ℕ} (X : TorusChain) (g : StepGrid) (b b' c : ℝ) (i : ℕ) (x : X.Grp i),
    Real.exp 1 ≤ b → 0 ≤ b' →
    let s := Real.log b
    let S := X.liftBlocks g i x (s ^ 14)
    let χ := fun (p : Config (X.Grp i) n × Config (X.Grp (i + 1)) n) =>
      X.liftCutoff g b b' i x p.1 p.2
    Continuous χ ∧
    MeasurableSet {p : Config (X.Grp i) n × Config (X.Grp (i + 1)) n |
      X.LiftGood g b b' i S p.1 p.2} ∧
    ∀ q V,
      1 ≤ min s (X.liftChordWeight g b b' c i x q V) ∧
      0 ≤ χ (q, V) ∧ χ (q, V) ≤ 1 ∧
      (X.LiftGood g b b' i S q V → χ (q, V) = 1) ∧
      (χ (q, V) ≠ 0 → ∀ e, X.liftPatchChords g b b' i S q V e < 2 * s)


/-- p.lift.product/gradient, removal of the clipped chord factor (L4276–L4281).
Also used for the powers one and two at L4671–L4677. The lag is large enough at
both adjacent levels. A deterministic coefficient satisfies the future test at any lag.
The weight fed to `LocChords` is `|f|^p`, which has its L² moment by assumption. -/
def LiftChordLag.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass),
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ),
      LocRegularRules K φ L A C_L σpoly →
    ∀ P Dlog H M₀ a : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ → 0 < a →
    ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (p : ℝ), 1 ≤ p → ∃ C c P₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < P₀ ∧
    ∀ Pper : ℝ, P₀ ≤ Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
      (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
      LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ → B₀ ≤ B m₀ →
      let X := rectChain t w
      let μ := X.locHistoryLaw (n := n) K.grid b β J
      ∀ (i : Fin J), i.val < m₀ → ∀ (f : X.LocHistory J n → ℝ),
        X.IsLocFuture (i.val + 2 + locLag (2 * C₁) (b i)) f →
        MemLp f (ENNReal.ofReal (2 * p)) μ →
        ∀ (x : X.Grp i) (r : ℕ), r = 1 ∨ r = 2 →
          let z := fun h : X.LocHistory J n =>
            min (Real.log (b i)) (X.liftChordWeight (K.grid i) (b i) (b (i.val + 1))
              a i x (h i.castSucc) (h i.succ)) ^ r * f h
          MemLp z (ENNReal.ofReal p) μ ∧
          eLpNorm z (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ +
            ENNReal.ofReal (C * Real.exp (-c * Real.log (b i) ^ 5)) *
              eLpNorm f (ENNReal.ofReal (2 * p)) μ

end SigmaModel

