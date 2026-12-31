module

public import SigmaModel.Statements.Entropy.Windows

/-!
# EntropyWindowSelection (P2:L5355–5357, L5370–5374). Port of the architect's Selection.lean.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

theorem EntropyWindowSelection.proof : EntropyWindowSelection.Stmt := by
  intro I _ X _ _ f
  classical
  have h (i : I) : ∃ x : X i, (∑ y, f i y) / (Fintype.card (X i) : ℝ) ≤ f i x := by
    obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (f i) Finset.univ_nonempty
    refine ⟨x, (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).2 ?_⟩
    calc
      _ ≤ ∑ y : X i, f i x := Finset.sum_le_sum (fun y hy => hx y hy)
      _ = _ := by simp [mul_comm]
  choose choice hchoice using h
  exact ⟨choice, hchoice⟩

end SigmaModel
