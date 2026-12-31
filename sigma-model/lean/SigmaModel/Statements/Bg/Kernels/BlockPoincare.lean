module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# b.block-poincare

Users are `p.obs.scalar/covariance` (L863–L867), `u.s45.precision` (L1237–L1248),
and `l.count.incline` (L6663–L6670). The weights are the normalized nonnegative observation
weights (L763). They sum to one even on a single-site block. For ordinary blocks use coordinate
paths. For inclined blocks use the paths of L6663–L6665 and erase loops. Whole blocks can be
summed on rectangles (L2781). All constants are explicit in the site count and path length.

The uniform-average reference is balaban-lean, `Balaban/Green/BlockPoincare.lean`,
`Balaban.blockPoincare_latticeEnergy` (repository `LICENSE`, Apache-2.0).
This weighted path form also covers inclined blocks.
-/

@[expose] public section

open scoped BigOperators

namespace SigmaModel.Bg

/-- Weighted block fluctuation and squared norm, controlled by internal paths and the block mean. -/
def BlockPoincare.Stmt : Prop :=
  ∀ (ι E V : Type) [Fintype ι] [Fintype E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ends : E → ι × ι) (D : ℕ) (w : ι → ℝ),
    (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 →
    (∀ x y, ∃ (k : ℕ) (v : Fin (k + 1) → ι) (edge : Fin k ↪ E),
      k ≤ D ∧ v 0 = x ∧ v (Fin.last k) = y ∧
        ∀ j, ends (edge j) = (v j.castSucc, v j.succ) ∨
          ends (edge j) = (v j.succ, v j.castSucc)) →
    ∀ f : ι → V,
      let mean := ∑ x, w x • f x
      let energy := ∑ e, ‖f (ends e).1 - f (ends e).2‖ ^ 2
      (∑ x, ‖f x - mean‖ ^ 2) ≤ (Fintype.card ι : ℝ) * D * energy ∧
      (∑ x, ‖f x‖ ^ 2) ≤ 2 * (Fintype.card ι : ℝ) * (D * energy + ‖mean‖ ^ 2)

/-- The square-block estimate with quadratic dependence on the side, as used at L2334.
The constant `A` is the bump upper bound from L763. Coordinate paths give the energy
estimate with the displayed constants, uniform in the side and the target space. -/
def SquareBlockPoincare.Stmt : Prop :=
  ∀ (A : ℝ), 0 ≤ A → ∀ (L : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V],
    let S := Fin 2 → Fin (L + 1)
    ∀ (w : S → ℝ), (∀ x, 0 ≤ w x ∧ w x ≤ A / (L + 1 : ℝ) ^ 2) → (∑ x, w x) = 1 →
    ∀ f : S → V,
      let mean := ∑ x, w x • f x
      let energy := ∑ x : S, ∑ μ,
        if h : (x μ : ℕ) + 1 < L + 1 then
          ‖f (Function.update x μ ⟨(x μ : ℕ) + 1, h⟩) - f x‖ ^ 2
        else 0
      (∑ x, ‖f x - mean‖ ^ 2) ≤ 2 * A * (L + 1 : ℝ) ^ 2 * energy ∧
      (∑ x, ‖f x‖ ^ 2) ≤
        4 * A * (L + 1 : ℝ) ^ 2 * energy + 2 * (L + 1 : ℝ) ^ 2 * ‖mean‖ ^ 2

end SigmaModel.Bg
