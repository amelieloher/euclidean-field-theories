module

public import SigmaModel.Proofs.Reflection.Form.Plane
public import SigmaModel.Proofs.Reflection.Rayleigh.SpinLower

/-!
# Positivity of half-plane moments (L6599–L6604, L6614)

Split the shifts evenly across the two factors of the reflection form and
apply site or bond reflection positivity according to the parity.
-/

public section

open MeasureTheory Function

namespace SigmaModel.ReflectionComparison

/-- Reflection moments of any bounded local half-plane test are nonnegative. -/
theorem moment_nonneg {n : ℕ} {hn : 0 < n} {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)}
    (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ)
    {F : Config (Site 0 0) n → ℝ} (hF : IsHalfLocal F) (t : ℕ) :
    0 ≤ reflForm μ.1 F (F ∘ shiftOne^[t]) := by
  let k := t / 2
  have h : t = k + k ∨ t = k + (k + 1) := by dsimp [k]; omega
  have hp := PlaneCutPositivity.proof n hn β hβ μ hμ _
    (ReflectionRayleigh.halfLocal_iterate hF k)
  rcases h with ht | ht
  · rw [ht, ReflectionRayleigh.reflForm_split hβ hμ hF hF]
    exact hp.1
  · rw [ht, ReflectionRayleigh.reflForm_split hβ hμ hF hF, Function.iterate_succ]
    exact hp.2

end SigmaModel.ReflectionComparison
