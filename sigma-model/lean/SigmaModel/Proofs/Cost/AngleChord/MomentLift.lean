module

public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Defs.Spin.Prediction
public import SigmaModel.Proofs.Cost.AngleChord.WeightedDifference

/-! Transfer the one-level prediction moments to the history in L5007–L5010. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CostAngleChord

theorem lift_moment {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {β : ℝ} {Ag : ℕ → ℝ} {E : Type} [NormedAddCommGroup E]
    (hn : 3 ≤ n) (hcompat : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k) (i : Fin (J + 1))
    (p : ℝ≥0) (f : Config (X.Grp i) n → E) (C : ℝ) (hC : 0 ≤ C)
    (hf : SpinLpLe (X.locMarginal g b β i) p f C) :
    MemLp (fun v : X.LocHistory J n => f (v i)) (p : ℝ≥0∞)
      (X.locHistoryLaw g b β J) ∧
    lpNorm (fun v : X.LocHistory J n => f (v i)) (p : ℝ≥0∞)
      (X.locHistoryLaw g b β J) ≤ C := by
  apply lp_of_eLp_le (hf.1.comp_measurable (measurable_pi_apply i)) hC
  exact (Tools.history_level_eLpNorm (β := β) hn hcompat hr i _ f
    hf.1.aestronglyMeasurable).trans_le hf.2

end SigmaModel.CostAngleChord
