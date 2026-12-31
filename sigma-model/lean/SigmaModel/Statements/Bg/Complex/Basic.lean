module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# b.l1-families

Shared literal sums for the weighted coefficient families used at L1899–L1986
and L3472–L3487. Summability at each use is supplied by the statements in
`L1Families.lean`.
-/

@[expose] public section

open scoped BigOperators

namespace SigmaModel.Bg

/-- The nonnegative majorant when all slot weights are nonnegative. -/
noncomputable def familyMajorant {κ I K : Type*} [Fintype κ] [NormedField K]
    (w : κ → I → ℝ) (c : (κ → I) → K) (a : κ → I) : ℝ :=
  ‖c a‖ * ∏ j, w j (a j)

/-- The weighted absolute coefficient sum. -/
noncomputable def familyNorm {κ I K : Type*} [Fintype κ] [NormedField K]
    (w : κ → I → ℝ) (c : (κ → I) → K) : ℝ :=
  ∑' a, familyMajorant w c a

/-- Monomial evaluated against a family of slot inputs. -/
noncomputable def familyTerm {κ I K : Type*} [Fintype κ] [NormedField K]
    (c : (κ → I) → K) (φ : κ → I → K) (a : κ → I) : K :=
  c a * ∏ j, φ j (a j)

/-- Substitution by a product of single-slot kernels. -/
noncomputable def familySubst {κ I J K : Type*} [Fintype κ] [NormedField K]
    (M : κ → I → J → K) (c : (κ → I) → K) (b : κ → J) : K :=
  ∑' a, c a * ∏ j, M j (a j) (b j)

end SigmaModel.Bg
