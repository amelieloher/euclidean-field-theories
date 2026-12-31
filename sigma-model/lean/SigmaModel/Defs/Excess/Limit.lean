module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! e.count.limit (L7125–L7130), x.s16.uV (L7132–L7137), and u.s16.normlimit (L7139–L7148). -/

@[expose] public section

open Filter
open scoped Topology

namespace SigmaModel

/-- Convergence at all moving legal arguments, with a common neighbourhood at each point. -/
def CountConvergesAt (U : Filter ℝ) (h : ℝ → ℕ) (g : ℝ → ℝ → ℕ → ℝ)
    (X Y value : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ᶠ β in U, ∀ (t : ℝ) (w : ℕ),
    2 ≤ t → 3 ≤ w → |t / h β - X| < η → |(w : ℝ) / h β - Y| < η →
    |g β t w - value| < ε

def CountLimit (U : Filter ℝ) (h : ℝ → ℕ) (g : ℝ → ℝ → ℕ → ℝ)
    (s₀ C : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  (∀ X > s₀, ∀ Y > s₀, CountConvergesAt U h g X Y (G X Y) ∧
    G X Y = G Y X ∧ 0 ≤ G X Y ∧ G X Y ≤ C * X * Y) ∧
  (∀ Y > s₀, ConvexOn ℝ (Set.Ioi s₀) (fun X => G X Y) ∧
    AntitoneOn (fun X => G X Y / (X * Y)) (Set.Ioi s₀))

noncomputable def countArea (s₀ : ℝ) (G : ℝ → ℝ → ℝ) : ℝ :=
  sInf {v | ∃ X > s₀, ∃ Y > s₀, v = G X Y / (X * Y)}

noncomputable def countResidual (s₀ : ℝ) (G : ℝ → ℝ → ℝ) (X Y : ℝ) : ℝ :=
  G X Y - countArea s₀ G * X * Y

noncomputable def countSlope (s₀ : ℝ) (G : ℝ → ℝ → ℝ) (Y : ℝ) : ℝ :=
  sInf ((fun X => countResidual s₀ G X Y / X) '' Set.Ioi s₀)

noncomputable def countRemainder (s₀ : ℝ) (G : ℝ → ℝ → ℝ) (X Y : ℝ) : ℝ :=
  countResidual s₀ G X Y - X * countSlope s₀ G Y

/-- The real-time and integer-mesh comparisons used by the compactness argument. -/
def CountMesh (g : ℝ → ℕ → ℝ) : Prop :=
  (∀ w ≥ 3, ConvexOn ℝ (Set.Ici 2) (fun t => g t w) ∧
    AntitoneOn (fun t => g t w / (t * w)) (Set.Ici 2)) ∧
  (∀ t w : ℕ, 3 ≤ t → 3 ≤ w → g t w = g w t) ∧
  (∀ t : ℕ, 3 ≤ t → AntitoneOn (fun w : ℕ => g t w / ((t : ℝ) * w)) (Set.Ici 3))

/-- Properties of the area-subtracted limit used by the continuation and the width estimate. -/
def CountLimitShape (s₀ C : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  let u := countSlope s₀ G
  let V := countRemainder s₀ G
  0 ≤ countArea s₀ G ∧
  ConvexOn ℝ (Set.Ioi s₀) u ∧ AntitoneOn u (Set.Ioi s₀) ∧
  Tendsto (fun Y => u Y / Y) atTop (𝓝 0) ∧
  (∀ Y > s₀, 0 ≤ u Y ∧ u Y ≤ C * Y ∧
    Tendsto (fun X => countResidual s₀ G X Y / X) atTop (𝓝 (u Y)) ∧
    AntitoneOn (fun X => V X Y) (Set.Ioi s₀) ∧ ∀ X > s₀, 0 ≤ V X Y)

/-- Joint moving-width limits for the leading term and the logarithm of the excited count. -/
def CountNormLimits (U : Filter ℝ) (h : ℝ → ℕ) (s₀ : ℝ) (G : ℝ → ℝ → ℝ)
    (a : ℝ → ℕ → ℝ) (s : ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∀ X > s₀, ∀ Y > s₀,
    CountConvergesAt U h (fun β _ w => (h β : ℝ) * a β w) X Y
      (countArea s₀ G * Y + countSlope s₀ G Y) ∧
    CountConvergesAt U h (fun β t w => Real.log (1 + s β t w)) X Y
      (countRemainder s₀ G X Y)

end SigmaModel
