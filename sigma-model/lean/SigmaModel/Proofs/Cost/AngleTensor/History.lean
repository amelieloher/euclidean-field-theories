module

public import SigmaModel.Statements.Loc.Chain
public import SigmaModel.Statements.Cost.Angles
public import SigmaModel.Proofs.Loc.History.Restriction
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Prefixes of rectangular history laws
The terminal fibre of L4996 and the finite histories used at L5020.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace SigmaModel.CostAngleTensor

noncomputable section

private def finiteHistoryLaw (n j : ℕ) (t w : Fin (j + 1) → ℕ)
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

/-- Any observable constructed from the finite list of sides can be evaluated
on either extension of that list. -/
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
    funext fun i => (hs i (Nat.le_of_lt_succ i.isLt)).1
  have hw : (fun i : Fin (j + 1) => w i) = (fun i : Fin (j + 1) => w' i) :=
    funext fun i => (hs i (Nat.le_of_lt_succ i.isLt)).2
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

/-- Extracting a prefix of a compatible regular history preserves its Lp norms. -/
theorem prefix_eLpNorm {n J j : ℕ} {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {A : ℕ → ℝ}
    (hn : 3 ≤ n) (hX : X.IsCompatible g J)
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) (hj : j ≤ J)
    {E : Type} [NormedAddCommGroup E] (f : X.LocHistory j n → E)
    (hf : AEStronglyMeasurable f (X.locHistoryLaw g b β j)) (p : ℝ≥0∞) :
    eLpNorm (fun q : X.LocHistory J n =>
      f (fun k => q (Fin.castLE (Nat.succ_le_succ hj) k))) p
      (X.locHistoryLaw g b β J) = eLpNorm f p (X.locHistoryLaw g b β j) := by
  let r : X.LocHistory J n → X.LocHistory j n :=
    fun q k => q (Fin.castLE (Nat.succ_le_succ hj) k)
  have hmap := LocHistoryRestriction.proof n hn g A b β J X hX hr j hj
  change (X.locHistoryLaw g b β J).map r = _ at hmap
  have hr' : Measurable r := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [← hmap] at hf ⊢
  exact (eLpNorm_map_measure hf hr'.aemeasurable).symm

end

end SigmaModel.CostAngleTensor
