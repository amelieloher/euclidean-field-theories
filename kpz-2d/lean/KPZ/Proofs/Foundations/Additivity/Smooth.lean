module

public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Independence.Isometry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Additivity of a regular white noise along smooth families

For a regular white noise, along a smooth family `z ↦ g z ∈ H` indexed by `ℝ² × ℝ²` the map
`z ↦ ξ(g z)(ω)` is continuous for almost every `ω` (the family is transported to `ℝ⁴` by a
linear equivalence), and two such families add at *all* parameters off one null set: the identity
`ξ(g₁ + g₂) = ξ g₁ + ξ g₂` holds almost surely at the points of a countable dense set, and both
sides are continuous. This is the first step of `AdditivityAlongBridges`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.Additivity

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

/-- Along a smooth family indexed by `ℝ² × ℝ²`, a regular noise is almost surely continuous. -/
theorem ae_continuous_plane (hξ : IsRegularWhiteNoise l ξ P) {g : Plane × Plane → NoiseSpace l}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ∀ᵐ ω ∂P, Continuous fun z => ξ (g z) ω := by
  have hfin : Module.finrank ℝ (Fin 4 → ℝ) = Module.finrank ℝ (Plane × Plane) := by
    simp [Module.finrank_prod]
  let e : (Fin 4 → ℝ) ≃L[ℝ] Plane × Plane := ContinuousLinearEquiv.ofFinrankEq hfin
  filter_upwards [hξ.continuous_smooth 4 (g ∘ e) (hg.comp e.contDiff)] with ω hω
  have := hω.comp e.symm.continuous
  simpa [Function.comp_def] using this

/-- Two smooth families of test functions: almost surely, for all parameters at once,
`ξ(g₁ z + g₂ z) = ξ(g₁ z) + ξ(g₂ z)`. -/
theorem ae_add_all (hξ : IsRegularWhiteNoise l ξ P) {g₁ g₂ : Plane × Plane → NoiseSpace l}
    (h₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (h₂ : ContDiff ℝ (⊤ : ℕ∞) g₂) :
    ∀ᵐ ω ∂P, ∀ z, ξ (g₁ z + g₂ z) ω = ξ (g₁ z) ω + ξ (g₂ z) ω := by
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense (Plane × Plane)
  have hq : ∀ᵐ ω ∂P, ∀ q ∈ S, ξ (g₁ q + g₂ q) ω = ξ (g₁ q) ω + ξ (g₂ q) ω :=
    (ae_ball_iff hS).2 fun q _ => NoiseGen.noise_add_ae hξ.toIsWhiteNoise _ _
  filter_upwards [hq, ae_continuous_plane hξ h₁, ae_continuous_plane hξ h₂,
    ae_continuous_plane hξ (h₁.add h₂)] with ω h1 c1 c2 c12
  exact fun z => congrFun (Continuous.ext_on hd c12 (c1.add c2) h1) z

end KPZ.Foundations.Additivity
