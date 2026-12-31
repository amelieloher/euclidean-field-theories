module

public import SigmaModel.Proofs.Step.OrbitSupport.Geometry

/-! A spare lattice step in the output test ball of the short orbit (L1804, L1826). -/

public section

namespace SigmaModel.Orbit

open OrbitSupport

/-- The support containment estimate also leaves a layer of width one, after the
large-step threshold has been increased by a fixed amount. -/
theorem orbit_region_interior {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X₀ : StepData) (hg : X₀.g.IsLawful) (x : Lattice) (Q : Finset Lattice)
    (hM' : (15 : ℝ) ≤ X₀.M') (hMM : (X₀.M : ℝ) ≤ 2 * X₀.M')
    {C : ℝ} (hC : 0 < C)
    (hdiam : ∀ y ∈ Q, (Periods.plane.graphDist x y : ℝ) ≤
      C * X₀.M * Periods.plane.load X₀.M Q)
    (hside : (8 * (20 + 4 * C)) ^ 2 ≤ (X₀.g.side : ℝ))
    (hload : (Periods.plane.load X₀.M Q : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ))
    (γ : Bool × Bool × Bool) :
    (X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩).regionOf x (Q.image (turnAt γ x)) ⊆
      Periods.plane.ball (X₀.M' - 1) (X₀.g.index x) := by
  let X₁ := { X₀ with M' := X₀.M' - 1 }
  have hMnat : 1 ≤ X₀.M' := by exact_mod_cast (show (1 : ℝ) ≤ X₀.M' by linarith)
  have hMcast : (X₁.M' : ℝ) = (X₀.M' : ℝ) - 1 := by
    dsimp [X₁]
    rw [Nat.cast_sub hMnat]
    simp
  have hM₁ : (14 : ℝ) ≤ X₁.M' := by rw [hMcast]; linarith
  have hMM₁ : (X₁.M : ℝ) ≤ 4 * X₁.M' := by rw [hMcast]; dsimp [X₁]; linarith
  exact orbit_region_subset (𝕜 := 𝕜) (n := n) X₁ hg x Q hM₁ hMM₁ hC hdiam hside hload γ

end SigmaModel.Orbit
