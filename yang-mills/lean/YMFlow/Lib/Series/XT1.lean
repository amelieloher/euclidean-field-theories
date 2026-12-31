module

public import YMFlow.Lib.Series.Series04

/-!
# YMFlow.Lib.Series.XT1

Library subject `Series`: a declaration held by two M3 proofs, copied here from one of them unchanged except for its
namespace and the names of the library lemmas it uses. Sources:

- `YMFlow.M3.Proofs.Planes.SigSym` (`coefProd_two`, the canonical copy)
- `YMFlow.M3.Proofs.Ends` (the same statement under another name)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series

open YMFlow

/-- The coefficient of order two of a product of two jets. -/
theorem coefProd_two (f g : Fin 3 → ℝ) : coefProd ![f, g] 2 = f 0 * g 2 + f 1 * g 1 + f 2 * g 0 := by
  have e : (![f, g] : Fin 2 → Fin 3 → ℝ) = Fin.cons f ![g] := rfl
  have h1 : ∀ k : Fin 3, coefProd ![g] (k : ℕ) = g k := coefProd_one g
  have h0' : coefProd ![g] 0 = g 0 := h1 0
  have h1' : coefProd ![g] 1 = g 1 := h1 1
  have h2' : coefProd ![g] 2 = g 2 := h1 2
  rw [e, coefProd_cons, Fin.sum_univ_three]
  simp [h0', h1', h2']

end YMFlow.Lib.Series
