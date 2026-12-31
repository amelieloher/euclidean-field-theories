module

public import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity

/-!
# Block-local noise increments, P2:L1070.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Finset

theorem mean_eq_off {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (Y : g.Y)
    (q q' : Config g.X n) (h : ∀ x, g.index x = Y → q x = q' x) :
    g.mean φ q Y = g.mean φ q' Y := by
  unfold Grid.mean
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : g.index x = Y
  · rw [h x hx]
  · simp [Q_support g φ Y x hx]

theorem Wzero_single {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (V : Config g.Y n)
    (q q' : Config g.X n) (x : g.X) (h : ∀ y ≠ x, q y = q' y) :
    g.Wzero φ q' V - g.Wzero φ q V =
      (g.noiseChord φ q' V (g.index x)) ^ 2 / 2 -
        (g.noiseChord φ q V (g.index x)) ^ 2 / 2 := by
  unfold Grid.Wzero
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (g.index x)]
  · intro Y _ hy
    have hm : g.mean φ q Y = g.mean φ q' Y := mean_eq_off φ Y q q' fun y hy' =>
      h y (fun he => hy (he ▸ hy').symm)
    simp [Grid.noiseChord, hm]
  · simp

/-- At identical positions the matching block spin fields and outputs give
identical noise increments. -/
theorem Wzero_increment_agree {g : Grid} {n : ℕ} (φ : ℝ → ℝ)
    (V V' : Config g.Y n) (q₀ q₁ q₀' q₁' : Config g.X n) (x : g.X)
    (hV : V (g.index x) = V' (g.index x))
    (h₁ : ∀ y ≠ x, q₀ y = q₁ y) (h₁' : ∀ y ≠ x, q₀' y = q₁' y)
    (ha₀ : ∀ y, g.index y = g.index x → q₀ y = q₀' y)
    (ha₁ : ∀ y, g.index y = g.index x → q₁ y = q₁' y) :
    g.Wzero φ q₁ V - g.Wzero φ q₀ V =
      g.Wzero φ q₁' V' - g.Wzero φ q₀' V' := by
  rw [Wzero_single φ V q₀ q₁ x h₁, Wzero_single φ V' q₀' q₁' x h₁']
  simp [Grid.noiseChord, hV, mean_eq_off φ _ q₀ q₀' ha₀, mean_eq_off φ _ q₁ q₁' ha₁]

end SigmaModel.CompactMinimumComparison
