module

public import SigmaModel.Defs.Excess.Limit

/-! e.count.limit (L7125–L7130), x.s16.uV (L7132–L7137), u.s16.normlimit (L7139–L7148). -/

@[expose] public section

open Filter
open scoped Topology

namespace SigmaModel

/-- A local uniform slope estimate on the scaled mesh, L7125–L7126.
Use `Bg.ConvexLine.Stmt` on larger rectangles. Integer sampling in time
costs at most order 1/h when comparing different integer widths. -/
def CountScaledMesh.Stmt : Prop :=
  ∀ (s₀ C a b : ℝ), 0 < s₀ → 0 < C → s₀ < a → a ≤ b →
    ∃ M : ℝ, 0 < M ∧ ∃ h₀ : ℕ, 0 < h₀ ∧
      ∀ (h : ℕ) (g : ℝ → ℕ → ℝ), h₀ ≤ h → CountMesh g →
      (∀ (t : ℝ) (w : ℕ), 2 ≤ t → 3 ≤ w → s₀ * h ≤ t → s₀ * h ≤ w →
        0 ≤ g t w ∧ g t w ≤ C * t * w / (h : ℝ) ^ 2) →
      ∀ (t t' : ℝ) (w w' : ℕ), 2 ≤ t → 2 ≤ t' → 3 ≤ w → 3 ≤ w' →
        t / h ∈ Set.Icc a b → t' / h ∈ Set.Icc a b →
        (w : ℝ) / h ∈ Set.Icc a b → (w' : ℝ) / h ∈ Set.Icc a b →
        |g t w - g t' w'| ≤
          M * (|t / h - t' / h| + |(w : ℝ) / h - (w' : ℝ) / h| + 1 / h)

/-- Compactness on the rescaled rectangle, L7125–L7130 (G12).
Inputs: `CountRealTime.Stmt`, `CountExcessBound.Stmt`, integer exchange of axes and
the integer-width comparisons. The domain starts at time two and width three.
The integer bilinear interpolants approximate the real-time values locally uniformly. -/
def CountCompactness.Stmt : Prop :=
  ∀ (h : ℝ → ℕ) (g : ℝ → ℝ → ℕ → ℝ) (s₀ C : ℝ),
    0 < s₀ → 0 < C → Tendsto h atTop atTop →
    (∀ᶠ β in atTop, CountMesh (g β)) →
    (∀ᶠ β in atTop, ∀ (t : ℝ) (w : ℕ), 2 ≤ t → 3 ≤ w →
      s₀ * h β ≤ t → s₀ * h β ≤ w →
      0 ≤ g β t w ∧ g β t w ≤ C * t * w / (h β : ℝ) ^ 2) →
    ∀ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ atTop →
      ∃ G : ℝ → ℝ → ℝ, CountLimit U h g s₀ C G

/-- Removing the area term, L7132–L7137. Inputs: the symmetry, area bound,
convexity and ratio monotonicity of `CountCompactness.Stmt`. Both infima
are over nonempty sets bounded below. -/
def CountShape.Stmt : Prop :=
  ∀ (U : Filter ℝ) (h : ℝ → ℕ) (g : ℝ → ℝ → ℕ → ℝ) (s₀ C : ℝ)
    (G : ℝ → ℝ → ℝ), 0 < s₀ → CountLimit U h g s₀ C G → CountLimitShape s₀ C G

/-- The cylinder rate and excited sum at moving widths, L7139–L7148.
Inputs: `CountShape.Stmt`, `CountRealTime.Stmt` and the decomposition in
`CountSpectrum.realExcess`. All sampled powers lie in the square-summability domain. -/
def CountNormLimit.Stmt : Prop :=
  ∀ (h : ℝ → ℕ) (g s : ℝ → ℝ → ℕ → ℝ) (a : ℝ → ℕ → ℝ) (s₀ C : ℝ),
    0 < s₀ → Tendsto h atTop atTop →
    (∀ᶠ β in atTop, ∀ w ≥ 3, AntitoneOn (fun t => s β t w) (Set.Ici 2) ∧
      ∀ t ≥ 2, 0 ≤ s β t w ∧ g β t w = Real.log (1 + s β t w) + t * a β w) →
    ∀ (U : Ultrafilter ℝ), (U : Filter ℝ) ≤ atTop →
    ∀ G : ℝ → ℝ → ℝ, CountLimit U h g s₀ C G → CountLimitShape s₀ C G →
      CountNormLimits U h s₀ G a s

end SigmaModel
