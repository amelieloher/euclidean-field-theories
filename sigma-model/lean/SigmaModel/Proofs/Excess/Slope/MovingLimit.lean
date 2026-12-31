module

public import SigmaModel.Defs.Excess.Limit

/-! Specializing moving-rectangle convergence for CountSlope (L7125–L7148).
-/

public section

open Filter
open scoped Topology

namespace SigmaModel

theorem CountConvergesAt.tendsto {U : Filter ℝ} {h : ℝ → ℕ} {g : ℝ → ℝ → ℕ → ℝ} {X Y v : ℝ}
    (hg : CountConvergesAt U h g X Y v) (t : ℝ → ℝ) (w : ℝ → ℕ)
    (ht : ∀ᶠ β in U, 2 ≤ t β) (hw : ∀ᶠ β in U, 3 ≤ w β)
    (htX : ∀ᶠ β in U, t β / h β = X) (hwY : ∀ᶠ β in U, (w β : ℝ) / h β = Y) :
    Tendsto (fun β => g β (t β) (w β)) U (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hev⟩ := hg ε hε
  filter_upwards [hev, ht, hw, htX, hwY] with β h0 h1 h2 h3 h4
  exact h0 _ _ h1 h2 (by simpa [h3] using hη) (by simpa [h4] using hη)

end SigmaModel
