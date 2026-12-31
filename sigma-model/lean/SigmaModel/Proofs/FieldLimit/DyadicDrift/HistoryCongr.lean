module

public import SigmaModel.Statements.Loc.Chain

/-! The history law through level `k` of a square chain
reads the sides through `k` only. This joins
the general sides of `FieldDyadicDrift.Stmt` with the tower sides of `FieldObservedAverage.Stmt`
(L7981–L8055). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel.FieldDyadicDrift

/-- Any property of the joint law through level `k` passes between two square chains with the same
sides through that level. `rectChain_level_congr` is the case of one level. -/
theorem rectChain_history_congr {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (k : ℕ)
    (T T' : ℕ → ℕ) [∀ i, NeZero (T i)] [∀ i, NeZero (T' i)] (h : ∀ i ≤ k, T i = T' i)
    (P : ∀ (τ : Fin (k + 1) → ℕ) [∀ i, NeZero (τ i)],
      Measure (∀ i, Config (Site (τ i) (τ i)) n) → Prop)
    (hP : P (fun i => T i) ((rectChain T T).locHistoryLaw (n := n) g b β k)) :
    P (fun i => T' i) ((rectChain T' T').locHistoryLaw (n := n) g b β k) := by
  let law : ∀ (τ : Fin (k + 1) → ℕ) [∀ i, NeZero (τ i)],
      Measure (∀ i, Config (Site (τ i) (τ i)) n) := fun τ _ =>
    (Measure.pi fun i => productUnif (Site (τ i) (τ i)) n).withDensity fun q =>
      ENNReal.ofReal (Real.exp (-periodEnergy (Periods.square (τ 0) (τ 0)).proj β (q 0)) /
          periodPartition (Periods.square (τ 0) (τ 0)).proj n β *
        ∏ i : Fin k, ∏ Y, (g i).blockKernel (b i)
          (fun j => (q i.castSucc ((Periods.square (τ i.castSucc) (τ i.castSucc)).siteOf (g i)
            (Periods.square (τ i.succ) (τ i.succ)) Y j) : Amb n)) (q i.succ Y))
  have key : ∀ (τ τ' : Fin (k + 1) → ℕ) [∀ i, NeZero (τ i)] [∀ i, NeZero (τ' i)], τ = τ' →
      P τ (law τ) → P τ' (law τ') := by
    intro τ τ' _ _ e hp
    subst e
    exact hp
  exact key (fun i => T i) (fun i => T' i) (funext fun i => h i (Nat.lt_succ_iff.1 i.2)) hP

end SigmaModel.FieldDyadicDrift
