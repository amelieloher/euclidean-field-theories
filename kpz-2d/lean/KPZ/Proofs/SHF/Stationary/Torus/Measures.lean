module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.SHF.Stationary.UniformBounds.Measure
import KPZ.Proofs.Foundations.StationaryShift.Geometry
import KPZ.Proofs.SHF.LimitProps.Pathwise
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The shifted and rotated measures of a height process

Deterministic identities for the measures `ν_t = e^{H_t - F_{R²}(H_0, 0)} dx` (`heightMeasure`)
of a height process `H`, at one sample point:

* `shiftedMeasures_heightMeasure`: if `H_s` is bounded above, the measures shifted by the time `s`
  and recentred at `z` (P4.1(vi)-(vii), `shiftedMeasures`) are the measures of the heights
  `r ↦ H_{s+r}(· + z)`;
* `map_heightMeasure_linear`: the image of `ν_t` under a linear isometry `A` is the measure of
  the heights `H_r ∘ A⁻¹` (the heat kernel is radial).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KPZ.SHF.TorusProof

/-- The translation `x ↦ x + z` of the plane. -/
public abbrev transl (z : Plane) : C(Plane, Plane) := ⟨fun x => x + z, by fun_prop⟩

/-- Recentring a measure with a density. -/
theorem recenter_withDensity (z : Plane) (f : Plane → ℝ≥0∞) :
    recenter z (volume.withDensity f) = volume.withDensity fun x => f (x + z) := by
  change (volume.withDensity f).map (MeasurableEquiv.subRight z) = _
  rw [LimitProps.withDensity_map_equiv _ (measurePreserving_sub_right volume z)]
  rfl

theorem inv_ofReal_exp_mul (a b : ℝ) :
    (ENNReal.ofReal (Real.exp a))⁻¹ * ENNReal.ofReal (Real.exp b) =
      ENNReal.ofReal (Real.exp (b - a)) := by
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos a), ← Real.exp_neg,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_eq_sub]

/-- **The shifted measures of a height process**: if `H_s` is bounded above, the measures `ν`
shifted by the time `s` and recentred at `z` are the measures of `r ↦ H_{s+r}(· + z)`. -/
public theorem shiftedMeasures_heightMeasure {R : ℝ} (hR : 0 < R ^ 2) {Ω : Type*}
    (H : ℝ → Ω → Height) (s : ℝ≥0) (z : Plane) (ω : Ω) {C : ℝ} (hC : ∀ x, H s ω x ≤ C)
    (t : ℝ≥0) :
    shiftedMeasures R s z (fun t => heightMeasure H R t) t ω =
      heightMeasure (fun r ω => (H (s + r) ω).comp (transl z)) R t ω := by
  have hm := UniformBoundsProof.heatMass_withDensity hR (H s ω).continuous.measurable hC
    (smoothedHeight (R ^ 2) (H 0 ω) 0) z
  have hne : (ENNReal.ofReal (Real.exp (smoothedHeight (R ^ 2) (H s ω) z -
      smoothedHeight (R ^ 2) (H 0 ω) 0)))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  simp only [shiftedMeasures, heightMeasure, NNReal.coe_add]
  rw [hm, recenter_withDensity, ← withDensity_smul' _ _ hne, add_zero]
  congr 1
  funext x
  have ht : smoothedHeight (R ^ 2) ((H s ω).comp (transl z)) 0 =
      smoothedHeight (R ^ 2) (H s ω) z := by
    simpa only [zero_add] using Foundations.StationaryShift.translate_smooth (R ^ 2) (H s ω) 0 z
  rw [Pi.smul_apply, smul_eq_mul, inv_ofReal_exp_mul, ht]
  congr 2
  change H (s + t) ω (x + z) - smoothedHeight (R ^ 2) (H 0 ω) 0 -
      (smoothedHeight (R ^ 2) (H s ω) z - smoothedHeight (R ^ 2) (H 0 ω) 0) =
    H (s + t) ω (x + z) - smoothedHeight (R ^ 2) (H s ω) z
  ring

/-- The smoothed height at `0` is invariant under linear isometries. -/
theorem smoothedHeight_comp_linear (A : Plane ≃ₗᵢ[ℝ] Plane) (b : ℝ) (h : Height) :
    smoothedHeight b (h.comp ⟨A.symm, A.symm.continuous⟩) 0 = smoothedHeight b h 0 := by
  have hmp : MeasurePreserving A.toHomeomorph.toMeasurableEquiv volume volume :=
    A.measurePreserving
  unfold smoothedHeight
  congr 1
  rw [← hmp.integral_comp' (fun y => heatKernel b (0 - y) *
    Real.exp ((h.comp ⟨A.symm, A.symm.continuous⟩) y))]
  congr 1
  funext x
  change heatKernel b (0 - A x) * Real.exp (h (A.symm (A x))) =
    heatKernel b (0 - x) * Real.exp (h x)
  simp only [heatKernel, zero_sub, norm_neg, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.symm_apply_apply]

/-- **The rotated measures of a height process**: the image of `ν_t` under a linear isometry `A`
is the measure of the heights `H_r ∘ A⁻¹`. -/
public theorem map_heightMeasure_linear (A : Plane ≃ₗᵢ[ℝ] Plane) {Ω : Type*}
    (H : ℝ → Ω → Height) (R t : ℝ) (ω : Ω) :
    (heightMeasure H R t ω).map A =
      heightMeasure (fun r ω => (H r ω).comp ⟨A.symm, A.symm.continuous⟩) R t ω := by
  have hmp : MeasurePreserving A.toHomeomorph.toMeasurableEquiv volume volume :=
    A.measurePreserving
  unfold heightMeasure
  change (volume.withDensity _).map A.toHomeomorph.toMeasurableEquiv = _
  rw [LimitProps.withDensity_map_equiv _ hmp, smoothedHeight_comp_linear]
  rfl

end KPZ.SHF.TorusProof
