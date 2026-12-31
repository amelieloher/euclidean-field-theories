module

public import YMFlow.M1.Defs.Common

/-!
# YMFlow.Lib.LatticeSym.RW1

Library subject `LatticeSym`: a declaration used by other proofs,
copied here unchanged except for its namespace. Source:

- `YMFlow.M456.Proofs.Sixth.Steps` (`plaqWithin_of`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.LatticeSym

open YMFlow

/-- The corners of a plaquette `(q,i,j)` in a set give `PlaqWithin`. -/
theorem plaqWithin_of {P : Pt ℤ → Prop} {q : Pt ℤ} {i j : Dir} (hij : i < j) (h0 : P q)
    (h1 : P (q + unit i)) (h2 : P (q + unit j)) (h3 : P (q + unit i + unit j)) :
    PlaqWithin P (q, ⟨(i, j), hij⟩) := by
  have h3' : P (q + unit j + unit i) := by rwa [add_right_comm]
  intro k
  fin_cases k <;> simp [Plaq.links, Link.tgt] <;> tauto

end YMFlow.Lib.LatticeSym
