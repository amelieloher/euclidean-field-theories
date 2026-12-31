module

public import SigmaModel.Defs.Cost.Cells
public import SigmaModel.Defs.Loc.Geometry
public import SigmaModel.Defs.Scales

/-!
# t.cost.trace/i, scale choice and strip (L5107–L5118)

The margin at m₀ is witnessed by j itself. The cutoff at which there is no
interior scale is included. The strip is taken in the translated coordinate
square, even when that square is a fundamental domain.
-/

@[expose] public section

namespace SigmaModel

/-- L5107–L5113. Both choices of m₀ use the branch `IsRemaining`. -/
def CostTraceScaleChoice.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → IsDyadic L → ∀ H p₀ Pper D₀ D₁ : ℝ,
    2 ≤ H → 1 ≤ p₀ → 0 < Pper → Pper ≤ D₀ → p₀ + D₀ + 10 < D₁ →
    ∃ C Bmin : ℝ, 0 ≤ C ∧ 1 < Bmin ∧
    ∀ β : ℝ, H ≤ β → ∀ j ≤ gridTop n L H β, ∀ B : ℕ → ℝ,
      (∀ i ≤ j, IsRemaining n β ((L : ℝ) ^ i) (B i)) → Bmin ≤ B j →
      let ℓ := (L : ℝ) ^ j
      let m₀ := ⌊Real.log (ℓ * B j ^ (-D₁)) / Real.log L⌋₊
      let r := ℓ * B j ^ (-(p₀ + 1))
      if m₀ = 0 then β / B j ≤ 1 + C * Real.log (B j) / B j
      else m₀ < j ∧ (j - m₀ : ℕ) ≤ C * Real.log (B j) ∧
        B j ≤ B m₀ ∧ B m₀ - B j ≤ C * Real.log (B j) ∧
        B m₀ ^ Pper ≤ (L : ℝ) ^ (j - m₀) ∧
        (L : ℝ) ^ m₀ * B m₀ ^ D₀ ≤ r ∧ r ≤ ℓ

/-- L5115. Removing whole layers leaves unions of microscopic cells on the
grid based at a. The cardinal estimate holds for a wrapped square and for
an empty interior. `w` counts complete cell layers. -/
def CostTraceStrip.Stmt : Prop :=
  ∀ (R u v w : ℕ) [NeZero R], 3 ≤ R → 0 < v → v ∣ u → u ∣ R →
    ∀ a : Site R R,
      let Q := square a u
      let h := w * v
      let S := square (a + ((h : ZMod R), (h : ZMod R))) (u - 2 * h)
      S ⊆ Q ∧
      (∀ x ∈ S, costCellOf a v x ⊆ S) ∧
      (∀ x ∈ Q \ S, costCellOf a v x ⊆ Q \ S) ∧
      (Q \ S).card ≤ 4 * h * u

end SigmaModel
