module

public import Phi44.Defs.P1b.Dynamics
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The lattice cells of the rescaled field

The cell `{y : ⌊Ry⌋ = x}` of `ℝ⁴` has volume `R⁻⁴` (paper line 4935, `f_R(x) = R ∫_{⌊Ry⌋=x} f`).
-/

open MeasureTheory Set

namespace Phi44.Proofs

/-- The cell `{y : ⌊Ry⌋ = x}`. -/
public theorem ou_volume_cell {R : ℝ} (hR : 0 < R) (x : Site) :
    volume (floorSite R ⁻¹' {x}) = ENNReal.ofReal ((R⁻¹) ^ 4) := by
  have hset : floorSite R ⁻¹' {x} = (fun y : Space => y.ofLp) ⁻¹'
      (Set.pi univ fun k : Fin 4 => Ico ((x k : ℝ) / R) (((x k : ℝ) + 1) / R)) := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_pi, mem_univ, forall_true_left, mem_Ico,
      floorSite, funext_iff]
    refine forall_congr' fun k => ?_
    rw [Int.floor_eq_iff, div_le_iff₀ hR, lt_div_iff₀ hR]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage]
  · rw [Real.volume_pi_Ico]
    have h : ∀ i : Fin 4, ((x i : ℝ) + 1) / R - (x i : ℝ) / R = R⁻¹ := fun i => by
      field_simp; ring
    simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  · exact (MeasurableSet.pi countable_univ fun k _ => measurableSet_Ico).nullMeasurableSet

end Phi44.Proofs
