module

public import Phi44.Statements.S1314.DynLimit

/-!
# Moving the backward heat argument to nonnegative times

Two reversals on intervals whose lengths differ by the desired shift
give stationarity of every finite time vector. In line 4993 this lets
the initial time of the backward heat argument be placed at zero.
-/

open MeasureTheory Set

namespace Phi44.Proofs

/-- All finite time vectors of a stationary reversible torus solution
have invariant law under nonnegative time shifts. -/
public theorem ou_torus_time_shift_map (hRev : TorusLangevinStationaryReversible.Stmt)
    {L : ℕ} [NeZero L] (mass g : ℝ) (hg : 0 < g)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ) (φ : ℝ → Ω → TorusField L)
    (hφ : IsTorusLangevinSolution L mass g (torusGibbs L mass g) ξ φ P)
    (n : ℕ) (t : Fin n → ℝ) (T s : ℝ) (hT : 0 ≤ T) (hs : 0 ≤ s)
    (ht : ∀ i, t i ∈ Icc 0 T) :
    P.map (fun ω i => φ (t i + s) ω) = P.map (fun ω i => φ (t i) ω) := by
  have h := (hRev L mass g hg Ω P ξ φ hφ).2
  have hR (i : Fin n) : T - t i ∈ Icc 0 (T + s) :=
    ⟨sub_nonneg.mpr (ht i).2, by linarith only [(ht i).1, hs]⟩
  have h₁ := h (T + s) (add_nonneg hT hs) n (fun i => T - t i) hR
  have h₂ := h T hT n t ht
  have he (i : Fin n) : T + s - (T - t i) = t i + s := by ring
  simpa only [he] using h₁.trans h₂

end Phi44.Proofs
