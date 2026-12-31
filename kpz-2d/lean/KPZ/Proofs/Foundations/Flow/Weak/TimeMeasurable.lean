module

public import KPZ.Defs.Flow
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime

/-!
# Joint measurability on time intervals

The weighted-path formula gives joint measurability in time and the sample point.
For the noise itself, take the logarithm of the weight of the constant path.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
  {ξ : NoiseSpace l → Ω → ℝ}

/-- The flow clamped to its starting time is measurable in time, initial height, and noise. -/
public theorem flowWeak_measurable_clamped_flow (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : Measurable (Function.uncurry ξ)) (s : ℝ) :
    Measurable (fun p : (ℝ × Height) × Ω => flow η d v ξ s (max p.1.1 s) p.1.2 p.2) := by
  let j (p : (ℝ × Height) × Ω) : (Ici s × Height) × Ω :=
    ((⟨max p.1.1 s, le_max_right _ _⟩, p.1.2), p.2)
  have he : Measurable j :=
    (((measurable_fst.fst.max measurable_const).subtype_mk).prodMk measurable_fst.snd).prodMk
      measurable_snd
  exact ((jointTime η d v l hd hv hdl Ω ξ hξ s).2.2).comp he

/-- Measurability of the noise field at a fixed point, with a fixed lower time endpoint. -/
public theorem flowWeak_measurable_noise_from (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (s : ℝ) (x : Plane) :
    Measurable (fun p : ℝ × Ω => noiseField η d v ξ s p.1 x p.2) := by
  let X := ContinuousMap.const ℝ x
  let j (p : ℝ × Ω) : (ℝ × Path) × Ω := ((p.1, X), p.2)
  have hj : Measurable j := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hw := (measurable_weight_endTime (η := η) hd hv hl hξ s).comp hj
  have ht : Measurable (fun p : ℝ × Ω => (volume (Icc s p.1)).toReal) := by
    simpa only [Real.volume_Icc, ENNReal.toReal_ofReal',
      sub_eq_add_neg, max_comm] using ((measurable_fst.add_const (-s)).max (measurable_const (a := 0)))
  have he : (fun p : ℝ × Ω => noiseField η d v ξ s p.1 x p.2) =
      fun p => Real.log (weight η d v ξ (Icc s p.1) X p.2) +
        pairPotential η d v 0 * (volume (Icc s p.1)).toReal / 2 := by
    funext p
    rw [weight, Real.log_exp, sub_add_cancel]
    rfl
  rw [he]
  exact (Real.measurable_log.comp hw).add ((ht.const_mul _).div_const _)

end KPZ.Foundations
