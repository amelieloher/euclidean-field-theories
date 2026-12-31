module

public import SigmaModel.Defs.Loc.Geometry
public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Statements.Loc.History

/-! l.loc.prefix/i (L2735-L2739, L2747-L2752), l.loc.prefix/ii (L2740-L2744, L2754-L2760),
u.s89.fullperiod (L2763) and l.loc.rectangle/ii (L2771, L2781-L2783). -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

/-- The geometric extension, retaining the same divisor witness and the admission condition.
The scale and strength inputs are the grid strengths from Theorem B and `StepScales.M`.
The resulting length can be used in `LocHistoryRestriction.Stmt` at any earlier depth.
A history of length `J` uses the prefix of length `J`, supplied by
`∀ j ≤ s.N, K.HasPrefix s C β b Y j`. -/
def LocPrefixExtension.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ (C_L : ℝ), 3 ≤ C_L →
    ∀ (P Dlog C H : ℝ), 0 ≤ C → 2 ≤ H → ∀ (K C₁ : ℝ), 0 < K → 0 < C₁ →
    ∀ Pper : ℝ, K + 3 < Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (β : ℝ), H ≤ β → ∀ (B b : ℕ → ℝ),
    let N := gridTop n L H β
    let s : StepScales n := ⟨L, H, P, Dlog, N⟩
    (∀ k ≤ N, IsRemaining n β ((L : ℝ) ^ k) (B k) ∧ |b k - B k| ≤ C) →
    ∀ (i j t w : ℕ), 3 ≤ t → 3 ≤ w → B₀ ≤ B i →
    LocMarginAt L N i j t w (B i) Pper →
    ∃ J ≤ j,
      (∀ k ≤ i, k + ⌈C₁ * Real.log (Real.log (b k))⌉₊ + 2 ≤ J) ∧
      ∀ k ≤ J,
        L ^ (j - k) ∣ t / L ^ k ∧ L ^ (j - k) ∣ w / L ^ k ∧
        (b k) ^ K ≤ (L : ℝ) ^ (j - k) ∧
        C_L * s.M k ≤ (t : ℝ) / (L : ℝ) ^ k ∧
        C_L * s.M k ≤ (w : ℝ) / (L : ℝ) ^ k

/-- A full weak side has the margin when the current remaining stiffness is large.
The threshold can depend on `H` (L2763). -/
def LocFullPeriodMargin.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ H : ℝ, 2 ≤ H → ∀ m : ℕ, 1 ≤ m →
    ∀ Pper : ℝ, 0 < Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ β : ℝ, H ≤ β → ∀ i ≤ gridTop n L H β, ∀ B : ℝ,
    IsRemaining n β ((L : ℝ) ^ i) B → B₀ ≤ B →
    ∀ t w, IsFullWeakPeriod n L m H β t → IsFullWeakPeriod n L m H β w →
      LocMarginAt L (gridTop n L H β) i (gridTop n L H β) t w B Pper

/-- Pointwise normalized action derivatives (L2742, L2760). Uses
`LocHistoryMarginals.Stmt`, the pointwise observation formula, and compact differentiation. -/
def LocActionDerivative.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (A : ℕ → ℝ) (Q : ℝ), 1 ≤ Q →
    ∀ (r : ℕ), 1 ≤ r → ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℕ → StepGrid) (X : TorusChain) (b : ℕ → ℝ) (β : ℝ) (J : ℕ),
      X.IsCompatible g J → b 0 = β → (∀ i ≤ J, 1 ≤ b i) →
      (∀ i < J, (g i).IsRegular A ∧ b i ≤ Q * b (i + 1)) →
      ∀ i ≤ J, ∀ (word : LocWord (X.Grp i) n), word.length = r → word.IsUnit →
      let U := X.locAction (n := n) g b β i
      Measurable (locWordDeriv word U) ∧
      ∀ q, ContDiff ℝ ∞ (fun t => U (locSpinFlow word t q)) ∧
        |locWordDeriv word U q| ≤ C * b i ^ r

/-- The locally averaged block kernel has pointwise log derivatives in both inputs and outputs.
Uses `BlockKernel.Stmt` and `Bg.SelectorFlatDeriv`; the exponent precedes the offered strength. -/
def LocBlockDerivative.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ A : ℕ → ℝ, ∀ r : ℕ, 1 ≤ r →
    ∃ E : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (g : StepGrid) (b : ℝ), g.IsRegular A → 1 ≤ b →
    ∀ (word : LocWord (g.block ⊕ Unit) n), word.length = r → word.IsUnit →
    ∀ q, |locWordDeriv word (fun V => Real.log (g.blockKernel b
      (fun k => if hk : k ∈ g.block then (V (.inl ⟨k, hk⟩) : Amb n) else 0)
      (V (.inr ())))) q| ≤ C * b ^ E

/-- Rectangle specialization of the shared lattice-prefix theorem. The given bulk data
and scalars are the same ones in `StepRules.HasPrefix`. Use `rectChain_isAdmitted` for the side
conditions. Take the prefix at `J` from `∀ j ≤ s.N, K.HasPrefix s C β b Y j`.
The resulting `StepRules.IsAvailable` identity is pointwise. -/
def LocRectanglePrefix.Stmt : Prop :=
  ∀ {n : ℕ} (K : StepRules) (s : StepScales n) (φ : ℝ → ℝ)
    (L t w J : ℕ) [NeZero L] [NeZero t] [NeZero w] (C β : ℝ) (b : ℕ → ℝ)
    (Y : ℕ → BulkPart ℝ n),
    K.grid = (fun _ => ordinaryGrid φ L) → K.HasPrefix s C β b Y J → J ≤ s.N →
    (∀ k ≤ J, C * s.M k ≤ (L : ℝ) ^ (J - k) * t ∧
      C * s.M k ≤ (L : ℝ) ^ (J - k) * w) →
    K.IsAvailable s β b Y J (rectChain (towerSide L t J) (towerSide L w J))

theorem locRectanglePrefix : LocRectanglePrefix.Stmt := by
  intro n K s φ L t w J _ _ _ C β b Y hg available hJ h
  apply available.2
  rw [hg]
  exact rectChain_isAdmitted φ L t w J s C hJ h

/-- Both clauses of l.loc.prefix (L2734-L2745), with the two derivatives separately available. -/
def LocPrefix.Stmt : Prop :=
  LocPrefixExtension.Stmt ∧ LocActionDerivative.Stmt ∧ LocBlockDerivative.Stmt

end SigmaModel


