module

public import SigmaModel.Statements.Loc.Chain
public import SigmaModel.Statements.Lift.Chords

/-! Reindexing finite rectangular history laws for L3809 and L4276.
The proof of prefix congruence adapts SigmaModel/Proofs/Cost/AngleTensor/History.lean
in this repository, with explicitly typed finite indices. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftChordProof

private noncomputable def finiteHistoryLaw (n j : ℕ) (t w : Fin (j + 1) → ℕ)
    [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) :
    Measure (∀ i : Fin (j + 1), Config (Site (t i) (w i)) n) :=
  (Measure.pi fun i : Fin (j + 1) => productUnif (Site (t i) (w i)) n).withDensity
    fun q => ENNReal.ofReal
      ((Real.exp (-periodEnergy (Periods.square (t 0) (w 0)).proj β (q 0)) /
        periodPartition (Periods.square (t 0) (w 0)).proj n β) *
      ∏ i : Fin j, ∏ Y, (g i).blockKernel (b i)
        (fun k => (q i.castSucc ((Periods.square (t i.castSucc) (w i.castSucc)).siteOf
          (g i) (Periods.square (t i.succ) (w i.succ)) Y k) : Amb n)) (q i.succ Y))

/-- Any assertion on the finite side list and its history law is transported
when the side lists agree through the history length. -/
theorem history_prefix_congr {n j : ℕ}
    (t w t' w' : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    [∀ i, NeZero (t' i)] [∀ i, NeZero (w' i)]
    (hs : ∀ i ≤ j, t i = t' i ∧ w i = w' i)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (P : ∀ (a c : Fin (j + 1) → ℕ) [∀ i, NeZero (a i)] [∀ i, NeZero (c i)],
      Measure (∀ i : Fin (j + 1), Config (Site (a i) (c i)) n) → Prop)
    (hP : P (fun i => t i) (fun i => w i) ((rectChain t w).locHistoryLaw g b β j)) :
    P (fun i => t' i) (fun i => w' i) ((rectChain t' w').locHistoryLaw g b β j) := by
  have ht : (fun i : Fin (j + 1) => t i) = (fun i : Fin (j + 1) => t' i) :=
    funext fun i => (hs i (by omega)).1
  have hw : (fun i : Fin (j + 1) => w i) = (fun i : Fin (j + 1) => w' i) :=
    funext fun i => (hs i (by omega)).2
  change P _ _ (finiteHistoryLaw n j (fun i => t i) (fun i => w i) g b β) at hP
  change P _ _ (finiteHistoryLaw n j (fun i => t' i) (fun i => w' i) g b β)
  have key : ∀ (a c a' c' : Fin (j + 1) → ℕ)
      [∀ i, NeZero (a i)] [∀ i, NeZero (c i)]
      [∀ i, NeZero (a' i)] [∀ i, NeZero (c' i)],
      a = a' → c = c' → P a c (finiteHistoryLaw n j a c g b β) →
        P a' c' (finiteHistoryLaw n j a' c' g b β) := by
    intro a c a' c' _ _ _ _ ha hc hp
    subst a c
    exact hp
  exact key _ _ _ _ ht hw hP

theorem chord_prefix_congr {n j : ℕ}
    (t w t' w' : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    [∀ i, NeZero (t' i)] [∀ i, NeZero (w' i)]
    (hs : ∀ i ≤ j, t i = t' i ∧ w i = w' i)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : Fin j) (k : ℕ)
    (p : ℝ) (A E : ℝ≥0∞)
    (h : let X := rectChain t w
         let μ := X.locHistoryLaw (n := n) g b β j
         ∀ (W : X.LocHistory j n → ℝ), X.IsLocFuture k W → MemLp W 2 μ →
           (∀ᵐ q ∂μ, 0 ≤ W q) → ∀ e : LocChord X i,
             locMoment μ p W (locChord g b i e) ≤
               A * locMoment μ p W (fun _ => 1) + E * eLpNorm W 2 μ ^ p⁻¹) :
    let X := rectChain t' w'
    let μ := X.locHistoryLaw (n := n) g b β j
    ∀ (W : X.LocHistory j n → ℝ), X.IsLocFuture k W → MemLp W 2 μ →
      (∀ᵐ q ∂μ, 0 ≤ W q) → ∀ e : LocChord X i,
        locMoment μ p W (locChord g b i e) ≤
          A * locMoment μ p W (fun _ => 1) + E * eLpNorm W 2 μ ^ p⁻¹ := by
  let P (a c : Fin (j + 1) → ℕ) [∀ l, NeZero (a l)] [∀ l, NeZero (c l)]
      (μ : Measure (∀ l : Fin (j + 1), Config (Site (a l) (c l)) n)) : Prop :=
    let T := Periods.square (a i.castSucc) (c i.castSucc)
    let U := Periods.square (a i.succ) (c i.succ)
    ∀ (W : (∀ l : Fin (j + 1), Config (Site (a l) (c l)) n) → ℝ),
      (Measurable W ∧ DependsOn W {l | k ≤ l.val}) → MemLp W 2 μ →
      (∀ᵐ q ∂μ, 0 ≤ W q) →
      ∀ e : EdgeOf (Site (a i.castSucc) (c i.castSucc)) ⊕ Site (a i.castSucc) (c i.castSucc),
        locMoment μ p W (fun q => Real.sqrt (b i) *
          match e with
          | .inl f => ‖T.diff (q i.castSucc) f‖
          | .inr x => ‖(q i.castSucc x : Amb n) - q i.succ (T.blockOf (g i) U x)‖) ≤
          A * locMoment μ p W (fun _ => 1) + E * eLpNorm W 2 μ ^ p⁻¹
  have hP : P (fun l => t l) (fun l => w l) ((rectChain t w).locHistoryLaw g b β j) := by
    intro W hW hLp hpos e
    have hh := h W hW hLp hpos e
    rcases e with e | x <;> unfold locChord at hh <;> exact hh
  have hP' := history_prefix_congr t w t' w' hs g b β P hP
  intro X μ W hW hLp hpos e
  rcases e with e | x <;> unfold locChord
  · exact hP' W hW hLp hpos (.inl e)
  · exact hP' W hW hLp hpos (.inr x)

end SigmaModel.LiftChordProof
