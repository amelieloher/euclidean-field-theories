module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic

/-!
# Interchange of a fourfold finite sum

# Interchange of a fourfold finite sum
(`M2/Proofs/CovExp/Quad.lean`), requested for M3 Annulus (`sum_swap4`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series

theorem sum_comm22 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (α × β))) (t := (Finset.univ : Finset (γ × δ)))
    (f := fun p q => f p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using h

end YMFlow.Lib.Series
