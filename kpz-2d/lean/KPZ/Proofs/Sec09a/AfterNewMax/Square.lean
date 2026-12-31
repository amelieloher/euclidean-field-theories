module

public import KPZ.Defs.Sec09a.Setting
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lemma 9.16: the uniform density on a centred square

Source: the proof of Lemma 9.16: "Use the uniform density on the disk in
(8.13)." The uniform density is taken on a closed axis-parallel square (`closedSquare`), which is
the shape in which Lemma 9.4 is stated (the proof of Lemma 9.16: "the disk ... inside a
square of side `√(tB)`"); the area is `a²` instead of `πρ²`.

* `volume_closedSquare_zero`: `|[-a/2, a/2]²| = a²`.
* `squareDensity`: the density `a⁻² 1_{[-a/2,a/2]²}(z 0)` on `Fin 1 → Plane`, of integral one.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.AfterNewMax

/-- The area of the square of side `a` centred at the origin. -/
theorem volume_closedSquare_zero {a : ℝ} (ha : 0 ≤ a) :
    volume (closedSquare (0 : Plane) a) = ENNReal.ofReal (a ^ 2) := by
  have hset : closedSquare (0 : Plane) a =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
        (Set.Icc (fun _ : Fin 2 => -(a / 2)) (fun _ : Fin 2 => a / 2)) := by
    ext x
    simp only [closedSquare, Set.mem_ofPred_eq, PiLp.zero_apply, sub_zero, Set.mem_preimage,
      Set.mem_Icc, Pi.le_def]
    refine Iff.trans (forall_congr' fun j => abs_le) ?_
    exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun h j => ⟨h.1 j, h.2 j⟩⟩
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show a / 2 - -(a / 2) = a by ring, ← ENNReal.ofReal_pow ha]

/-- The uniform density on the square of side `a`, as a density on `Fin 1 → Plane`. -/
noncomputable def squareDensity (a : ℝ) (z : Fin 1 → Plane) : ℝ≥0∞ :=
  (closedSquare (0 : Plane) a).indicator (fun _ => ENNReal.ofReal (a ^ 2)⁻¹) (z 0)

theorem measurableSet_closedSquare (c : Plane) (a : ℝ) : MeasurableSet (closedSquare c a) := by
  have : closedSquare c a = ⋂ j : Fin 2, {x : Plane | |x j - c j| ≤ a / 2} := by
    ext x; simp [closedSquare]
  rw [this]
  exact MeasurableSet.iInter fun j => measurableSet_le
    (continuous_abs.measurable.comp (((measurable_pi_apply j).comp
      (WithLp.measurable_ofLp 2 (Fin 2 → ℝ))).sub measurable_const)) measurable_const

theorem measurable_squareDensity (a : ℝ) : Measurable (squareDensity a) := by
  unfold squareDensity
  exact (measurable_const.indicator (measurableSet_closedSquare 0 a)).comp (measurable_pi_apply 0)

/-- The uniform density has integral one. -/
theorem lintegral_squareDensity {a : ℝ} (ha : 0 < a) : (∫⁻ z, squareDensity a z) = 1 := by
  have hm : Measurable (fun x : Plane => (closedSquare (0 : Plane) a).indicator
      (fun _ => ENNReal.ofReal (a ^ 2)⁻¹) x) :=
    measurable_const.indicator (measurableSet_closedSquare 0 a)
  have h := (volume_preserving_funUnique (Fin 1) Plane).lintegral_comp hm
  have h' : (∫⁻ z : Fin 1 → Plane, squareDensity a z) =
      ∫⁻ x : Plane, (closedSquare (0 : Plane) a).indicator
        (fun _ => ENNReal.ofReal (a ^ 2)⁻¹) x := h
  rw [h', lintegral_indicator (measurableSet_closedSquare 0 a), setLIntegral_const,
    volume_closedSquare_zero ha.le, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

end KPZ.AfterNewMax
