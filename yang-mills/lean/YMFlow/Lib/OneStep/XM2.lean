module

public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.Resolvent.Resolvent08
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.OneStep.OneStep09
public import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.Taylor.Taylor35
public import YMFlow.Lib.Torus.Torus07

/-!
# YMFlow.Lib.OneStep.XM2

Library subject `OneStep`: one declaration for each group of copies
found in the M2 proofs. Sources:

- `YMFlow.M2.Proofs.OnEvent.class_input` (OnEvent/TformT)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

open Finset YMFlow YMFlow.M2 Filter
open scoped ENNReal

variable {N : ℕ}

/-- The Hessian is in the class and the forms are inputs of l.graphs, with the same constants for all data. -/
theorem inputs_unif {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ) (q n : ℕ) (CW : ℝ) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
    ∀ W : Fin (q + 1) → LocalAction N c Cj, SecondDerivBounds (W 0).toLocalTerms CW →
      InClass η (c / 2) (W 0).kernel ∧ GraphsInput q n η (c / 2) (actionForms W) := by
  obtain ⟨η, hη, hη1, hcl⟩ := YMFlow.Lib.Resolvent.exists_class (N := N) hc Cj CW
  obtain ⟨M, hM, hfb⟩ := YMFlow.Lib.OneStep.forms_bound (N := N) (Cj := Cj) (q := q) (YMFlow.Lib.Taylor.SB.derivNorm N) hc n
  have hpos : 0 < min η (1 + M)⁻¹ := lt_min hη (by positivity)
  refine ⟨min η (1 + M)⁻¹, hpos, (min_le_left _ _).trans hη1, fun W hW =>
    ⟨YMFlow.Lib.Resolvent.inClass_mono (hcl _ hW) hpos (min_le_left _ _) le_rfl, fun h hh l hl _ hw => ?_⟩⟩
  have hl1 : 1 ≤ l := by omega
  have hf : actionForms W h l = coverForm (W ⟨h, Nat.lt_succ_of_le hh⟩).a l hl1 :=
    YMFlow.Lib.Torus.actionForms_eq W ⟨h, Nat.lt_succ_of_le hh⟩ l hl1
  refine ⟨hf ▸ YMFlow.Lib.Gaussian.coverForm_symm _ l hl1,
    hf ▸ YMFlow.Lib.OneStep.coverForm_transInv _ (W ⟨h, Nat.lt_succ_of_le hh⟩).dep l hl1,
    (hfb W h l (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h1 := inv_anti₀ hpos (min_le_right η (1 + M)⁻¹)
  rw [inv_inv] at h1
  linarith

end YMFlow.Lib.OneStep
