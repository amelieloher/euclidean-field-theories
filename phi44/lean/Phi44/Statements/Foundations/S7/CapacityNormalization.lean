module

public import Phi44.Defs.S7.Capacity

/-!
# Background: the renewed weight is a weight, and its minimum is attained (paper lines 1015–1020, 1056)
-/

@[expose] public section

open scoped Matrix

namespace Phi44

/-- **Background** (paper lines 1015–1020: "Both terms are nonnegative. The choice `u = 0` shows that `w̄ ≤ 1` if the absolute
constant `c` is small"; line 1056: "let `u_y` attain `E(ι_y)`"). Not a numbered statement. For the fixed cutoff `ι_y`
(`blockCutoff`) and constant `c = 1/1250` (`capacityConst`) of `Defs/Capacity`: if `D - δΔ_w ≥ 0` as a form (which `e.curv`,
`D ≥ γw + δΔ_w` with `γ ≥ 0` and `w ≥ 0`, gives), then the minimum of `e.cap` is attained at every `y`
(`CapacityAttained`; the objective is a convex quadratic whose second term `⟨u - ι_y, (-Δ + b⁻²)(u - ι_y)⟩` is positive
definite), `w̄` is a weight, and `w̄ ≤ 1233/1250`.

Proof of the bound: with `u = 0`, `w̄(y) ≤ (c/b²)⟨ι_y, (-Δ + b⁻²)ι_y⟩`; `ι_y` vanishes at distance `≥ b` from the block, so
its support has at most `(3b)⁴` sites; a nonzero difference `ι_y(x + e_k) - ι_y(x)` has an endpoint in the support, so there
are at most `8(3b)⁴` of them, each at most `4/(3b)` (`ι_y` is `4/(3b)`-Lipschitz for the torus distance). So the form is at
most `8 · 81 b⁴ · 16/(9b²) + 81 b⁴/b² = 1233 b²`.

Form: `D` need not be symmetric (only its quadratic form enters `e.cap`); `ϱ`, `δ`, `w` are arbitrary. These are fewer
hypotheses than at the uses (`p.capacity`, proof at line 1056; `p.adm`, line 1467, which needs `w̄` to be a weight for
`c.wcum`, line 1376). -/
def CapacityNormalization.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' →
  ∀ (ϱ δ : ℝ) (D : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ) (w : TorusField (b * N')),
    FormLE 0 (D - δ • weightedLaplacian ϱ w) →
    CapacityAttained b ϱ δ D w ∧ IsWeight (capacityWeight b ϱ δ D w) ∧
      ∀ y : TorusSite N', capacityWeight b ϱ δ D w y ≤ (1233 : ℝ) / 1250

end Phi44
