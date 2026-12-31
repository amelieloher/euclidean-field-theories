module

public import YMFlow.Paper.Defs.AppBLat

/-!
# YMFlow.Lib.Resolvent.XT1

Library subject `Resolvent`: a definition and a lemma held by two M3 proofs, copied here from one of them unchanged
except for their namespace. Sources:

- `YMFlow.M3.Proofs.Generator.Lev1` (`pp`, `mul_at_zero`: the canonical copies)
- `YMFlow.M3.Proofs.Slow.Base` (`mul0`, `mul_zero_eq`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open YMFlow

variable {N : ℕ} {S S' S'' : Type}

/-- The product of the kernels at `t = 0`. -/
def pp (f : S → S' → LieEnd N) (g : S' → S'' → LieEnd N) : S → S'' → LieEnd N := fun s s'' => ∑' s', f s s' * g s' s''

/-- A product of kernels at the order `0`. -/
theorem mul_at_zero (F : TKer N S S') (G : TKer N S' S'') : F.mul G 0 = pp (F 0) (G 0) := by
  funext s s''; simp [TKer.mul, pp, Fin.sum_univ_three]

end YMFlow.Lib.Resolvent
