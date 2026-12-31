module

public import Phi44.Defs.S7.Reference

/-!
# Background: `TT* = b⁻² I` (paper line 588)
-/

@[expose] public section

open scoped Matrix

namespace Phi44

/-- **Background** (paper line 588: "`TT* = b⁻²I`"): for odd `s`, the blocks `□_y` of side `s` of the torus of side `s N`
partition it into `N⁴` blocks of `s⁴` sites, so `T_s T_s* = s⁻² I`. Not a numbered statement. -/
def blockAvg_mul_transpose.Stmt : Prop :=
  ∀ (s : ℕ) [NeZero s], Odd s → ∀ (N : ℕ) [NeZero N],
    blockAvg s N * (blockAvg s N)ᵀ = ((s : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)

end Phi44
