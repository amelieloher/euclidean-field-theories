module

public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.M1.Defs.Derivs

/-!
# YMFlow.Lib.SUChart.XR2

Library subject `SUChart`: the gauge transformation `A ↦ Ad_{g(x)⁻¹} A_{(x,i)}` of a Lie field,
defined with the same body in an M2 and an M4–M6 proof, copied here unchanged except for its namespace.
Source:

- `YMFlow.M2.Proofs.OnEvent` (`EnergyT.lean`: `adF`, `adF_apply`, `adF_atLink`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- `A ↦ Ad_{g(x)⁻¹} A_{(x,i)}`. -/
def adF (g : Gauge (Torus L) N) : Field (Torus L) (Lie N) →L[ℝ] Field (Torus L) (Lie N) :=
  ContinuousLinearMap.pi fun e =>
    ((YMFlow.Lib.Taylor.adLI (g e.1)⁻¹).toContinuousLinearEquiv : Lie N →L[ℝ] Lie N).comp (ContinuousLinearMap.proj e)

theorem adF_apply (g : Gauge (Torus L) N) (A : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    adF g A e = adSU (g e.1)⁻¹ (A e) := rfl

theorem adF_atLink (g : Gauge (Torus L) N) (e : Link (Torus L)) (Y : Lie N) :
    adF g (atLink e Y) = atLink e (adSU (g e.1)⁻¹ Y) := by
  funext f
  rw [adF_apply]
  by_cases h : f = e
  · subst h; simp [atLink]
  · simp only [atLink, Pi.single_eq_of_ne h]
    exact map_zero (YMFlow.Lib.Taylor.adLI (g f.1)⁻¹)

end YMFlow.Lib.SUChart
