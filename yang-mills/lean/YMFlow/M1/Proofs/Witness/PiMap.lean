module

public import YMFlow.Defs.Measure
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Witness: product Haar measures under restriction and under coordinatewise maps
-/

@[expose] public section

namespace YMFlow.M1.Witness

open MeasureTheory YMFlow

variable {N : ℕ}

/-- The Haar measure of `SU(N)` is invariant under `v ↦ a v b⁻¹`. -/
theorem haar_map_conj (hL : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hR : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (a b : SU N) :
    (haarSU N).map (fun v => a * v * b⁻¹) = haarSU N := by
  have e : (fun v : SU N => a * v * b⁻¹) = (fun v => v * b⁻¹) ∘ (fun v => a * v) := rfl
  have m1 : Measurable fun v : SU N => v * b⁻¹ := measurable_id.mul_const _
  have m2 : Measurable fun v : SU N => a * v := measurable_const.mul measurable_id
  rw [e, ← Measure.map_map m1 m2, hL, hR]

end YMFlow.M1.Witness
