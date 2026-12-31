module

public import Phi44.Proofs.S1314.Cubic.PeriodicCutoff
public import Phi44.Proofs.S1314.Cubic.MassQuadrature

/-!
# Quadrature of the regular periodic symbol

For a fixed cutoff the finite torus sum tends to the corresponding
massless integral in the normalized angular chart.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

@[expose] public noncomputable def cubicRegularIntegral (s : ℕ) [NeZero s]
    (τ umin e u ν : ℝ) : ℝ :=
  ∫ x in cubicUnitCube, cubicPeriodicRegular s τ umin e u ν 0 (cubicAngularChart x)

/-- The regular finite sum converges uniformly as the mass and mesh size vanish. -/
public theorem cubic_periodic_regular_quadrature {s : ℕ} [NeZero s] (hs : Odd s) {τ umin e ε : ℝ}
    (hτ : τ ∈ Icc 0 2) (hmin : 0 < umin) (he : 0 < e) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ t₀ > (0 : ℝ), ∀ N ≥ N₀, ∀ [NeZero N], Even N →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ t₀ →
      ∀ u ∈ Icc umin 1, |(∑ p : TorusSite N, ∑ q : TorusSite N,
        cubicPeriodicRegular s τ umin e u ν t (cubicCenteredMomentum p, cubicCenteredMomentum q)) / (N : ℝ) ^ 8 -
          cubicRegularIntegral s τ umin e u ν| ≤ ε := by
  let C := Icc umin 1 ×ˢ Icc (1 / 2 : ℝ) 2
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  let A (z : ((ℝ × ℝ) × ℝ) × CubicAngularPair) : (ℝ × ℝ × ℝ) × CubicAngularPair :=
    ((z.1.1.1, z.1.1.2, z.1.2), z.2)
  have hA : Continuous A := by unfold A; fun_prop
  let H (z : (ℝ × ℝ × ℝ) × CubicAngularPair) :=
    cubicPeriodicRegular s τ umin e z.1.1 z.1.2.1 z.1.2.2 z.2
  have hH : Continuous H := cubic_periodic_regular_continuous hs hτ hmin he
  let F := H ∘ A
  have hF : Continuous F := hH.comp hA
  obtain ⟨N₀, t₀, ht₀, hN₀⟩ := cubic_centered_grid_massless hC F hF hε
  refine ⟨N₀, t₀, ht₀, ?_⟩
  intro N hN _ hEven ν hν t ht ht₁ u hu
  exact hN₀ N hN hEven (u, ν) ⟨hu, hν⟩ t ht ht₁

end Phi44.Proofs
