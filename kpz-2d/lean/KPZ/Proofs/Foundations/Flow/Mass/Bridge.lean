module

public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# The cut at the end of the active interval

Conditioning the bridge at the cut gives the density in
Section 8.2, with a test function at the joining point.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.Foundations.FlowMassProof

variable {Ω : Type} [MeasurableSpace Ω] {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {ξ : NoiseSpace l → Ω → ℝ} {s t b : ℝ}

private theorem bridge_start (z y : Plane) :
    ∀ᵐ X ∂bridge t (t + b) z y, X t = z := by
  have hm : Measurable (bridgePath t (t + b) z y) :=
    (Measurability.measurable_bridgePath t (t + b)).comp (measurable_prodMk_left (x := (z, y)))
  rw [bridge, ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval t) measurable_const)]
  filter_upwards [split_bridge_endpoints] with p hp
  simp [bridgePath, hp.1]

public theorem measurable_massKernel (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {r : ℝ} (htr : t ≤ r) :
    Measurable (fun q : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Icc s t) s r q.1.1 q.1.2 q.2) := by
  simp only [transitionKernel, inter_eq_left.mpr (Icc_subset_Icc le_rfl htr)]
  refine (ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)).mul ?_
  have hw := (Measurability.measurable_weight η hd hv hl hm measurableSet_Icc
    (Metric.isBounded_Icc s t)).ennreal_ofReal
  exact Measurability.measurable_lintegral_bridge s r
    (hw.comp (measurable_snd.prodMk measurable_fst.snd))

public theorem bridge_cut_mass (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) (hst : s < t) (hb : 0 < b)
    (ω : Ω) (x y : Plane) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (heatKernel (t + b - s) (y - x)) *
      (∫⁻ X, f (X t) * ENNReal.ofReal (weight η d v ξ (Icc s t) X ω)
        ∂bridge s (t + b) x y) =
      ∫⁻ z, transitionKernel η d v ξ (Icc s t) s t x z ω *
        ENNReal.ofReal (heatKernel b (y - z)) * f z := by
  let G (X : Path) := ENNReal.ofReal (weight η d v ξ (Icc s t) X ω)
  have hG : Measurable G := (Measurability.measurable_weight_path η hd hv hl hm
    measurableSet_Icc (Metric.isBounded_Icc s t) ω).ennreal_ofReal
  have hcut : t < t + b := by linarith
  have hsplit := bridgeSplit s t (t + b) hst hcut x y G (fun X => f (X t)) hG
    (hf.comp (ContinuousMap.measurable_eval t))
  have hleft (X : Path) : G (Path.clamp s t X) = G X :=
    congrArg ENNReal.ofReal (Additivity.weight_clamp η (d := d) (v := v)
      (ξ := ξ) (A := Icc s t) Subset.rfl X ω)
  have hright (X : Path) : Path.clamp t (t + b) X t = X t := by
    change X (max t (min (t + b) t)) = X t
    rw [min_eq_right hcut.le, max_self]
  have hval (z : Plane) : (∫⁻ X, f (X t) ∂bridge t (t + b) z y) = f z := by
    let :=  Measurability.isProbabilityMeasure_bridge t (t + b) z y
    rw [lintegral_congr_ae ((bridge_start (t := t) (b := b) z y).mono fun X hX => congrArg f hX)]
    simp
  simp_rw [hleft, hright, hval, add_sub_cancel_left] at hsplit
  have hflip : (∫⁻ X, f (X t) * G X ∂bridge s (t + b) x y) =
      ∫⁻ X, G X * f (X t) ∂bridge s (t + b) x y :=
    lintegral_congr fun X => mul_comm _ _
  rw [hflip, hsplit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  have hp := KPZ.Foundations.HeightHeat.kernel_pos (show 0 < t + b - s by linarith) (y - x)
  have h₁ := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.mpr hst) (z - x)
  have hc : ENNReal.ofReal (heatKernel (t + b - s) (y - x)) *
      ENNReal.ofReal (heatKernel (t - s) (z - x) * heatKernel b (y - z) /
        heatKernel (t + b - s) (y - x)) =
      ENNReal.ofReal (heatKernel (t - s) (z - x)) * ENNReal.ofReal (heatKernel b (y - z)) := by
    rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul h₁.le]
    congr 1
    field_simp
  rw [← mul_assoc, hc, transitionKernel, inter_self]
  change _ = (ENNReal.ofReal (heatKernel (t - s) (z - x)) *
    (∫⁻ X, G X ∂bridge s t x z)) * ENNReal.ofReal (heatKernel b (y - z)) * f z
  ac_rfl

end KPZ.Foundations.FlowMassProof

