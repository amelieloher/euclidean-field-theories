module

public import SigmaModel.Defs.Loc.History
public import SigmaModel.Statements.Obs.Law
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! x.s89.history (L2721-L2726, L2765, L3046-L3049, L3078-L3082). -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel

/-- `BlockKernel.Stmt` and compactness supply continuity, positivity and integrability.
Fubini and `ObserveMass.Stmt` identify every marginal, including the only level for `J = 0`. -/
def LocHistoryMarginals.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ)
    (J : ℕ) (X : TorusChain), X.IsCompatible g J →
    (∀ i < J, (g i).IsRegular A ∧ 0 < b i) →
    IsProbabilityMeasure (X.locHistoryLaw (n := n) g b β J) ∧
    ∀ i : Fin (J + 1), Continuous (X.locDensity (n := n) g b β i) ∧
      (∀ q, 0 < X.locDensity (n := n) g b β i q) ∧
      IsProbabilityMeasure (X.locMarginal (n := n) g b β i) ∧
      (X.locHistoryLaw (n := n) g b β J).map (fun q => q i) = X.locMarginal g b β i

/-- Forward and Bayes kernels of x.s89.history. The reverse law holds at every output, and
disintegrates against the entire future. `LocHistoryMarginals.Stmt` and `BlockKernel.Stmt`
supply positivity and joint measurability. -/
def LocHistoryKernels.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ)
    (J : ℕ) (X : TorusChain), X.IsCompatible g J →
    (∀ i < J, (g i).IsRegular A ∧ 0 < b i) →
    ∀ i : Fin J,
      let I := {k : Fin (J + 1) // i.succ ≤ k}
      let o : I := ⟨i.succ, le_rfl⟩
      let future : X.LocHistory J n → (∀ k : I, Config (X.Grp k.val.val) n) :=
        fun q k => q k.val
      let μ := X.locHistoryLaw (n := n) g b β J
      (∃ forward : Kernel (Config (X.Grp i) n) (Config (X.Grp (i + 1)) n),
        IsMarkovKernel forward ∧
        ∀ q, forward q = (productUnif (X.Grp (i + 1)) n).withDensity
          (fun V => ENNReal.ofReal (X.locTransition g b i q V))) ∧
      ∃ reverse : Kernel (∀ k : I, Config (X.Grp k.val.val) n) (Config (X.Grp i) n),
        IsMarkovKernel reverse ∧
        (∀ V, reverse V = X.locBelow g b β i (V o)) ∧
        (μ.map future) ⊗ₘ reverse = μ.map (fun q => (future q, q i.castSucc))

/-- Continuing a history preserves the joint law up to any earlier depth (L2765).
Integrating a last output uses `BlockKernel.Stmt`, then follows by finite induction. -/
def LocHistoryRestriction.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ)
    (J : ℕ) (X : TorusChain), X.IsCompatible g J →
    (∀ i < J, (g i).IsRegular A ∧ 0 < b i) →
    ∀ (j : ℕ) (h : j ≤ J),
      (X.locHistoryLaw (n := n) g b β J).map
          (fun q (k : Fin (j + 1)) => q (Fin.castLE (Nat.succ_le_succ h) k)) =
        X.locHistoryLaw g b β j

/-- Changing the grid origin reindexes only its microscopic input. On a finite quotient the
translation preserves the microscopic reference product and bond energy (L2721).
Thus translated histories can be read in coordinates relative to the new origin. -/
def LocMicroscopicTranslation.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (β : ℝ) (a : G),
      (periodLaw T.proj n β).map (fun q x => q (x + a)) = periodLaw T.proj n β

end SigmaModel
