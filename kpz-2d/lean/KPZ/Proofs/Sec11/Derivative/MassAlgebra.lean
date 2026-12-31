module

public import KPZ.Proofs.Sec11.Derivative.StartMass
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Weight

/-! # The unnormalized mass as a positive linear functional of the path factor -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

open Foundations

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
variable {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ}
variable {I : Set ℝ} {s u : ℝ} {y : Plane} {H : Ω → Height} {ω : Ω}

private theorem measurable_unnormalized_integrand
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ))
    (hI : MeasurableSet I) (G : Path → ℝ≥0∞) (hG : Measurable G) :
    Measurable fun x => ENNReal.ofReal (heatKernel (u - s) (y - x)) *
      (∫⁻ X, G X * ENNReal.ofReal (weight η d v ξ (I ∩ Icc s u) X ω) ∂bridge s u x y) *
      ENNReal.ofReal (Real.exp (H ω x)) := by
  let f (q : (Plane × Plane) × Ω) := ∫⁻ X,
    G X * ENNReal.ofReal (weight η d v ξ (I ∩ Icc s u) X q.2) ∂bridge s u q.1.1 q.1.2
  have hf : Measurable f := Measurability.measurable_inner η hd hv hl hξ hI s u hG
  let T (x : Plane) := ((x, y), ω)
  have hT : Measurable T := (measurable_id.prodMk measurable_const).prodMk measurable_const
  have hk : Measurable fun x => ENNReal.ofReal (heatKernel (u - s) (y - x)) := by
    unfold heatKernel
    fun_prop
  exact (hk.mul (hf.comp hT)).mul (H ω).continuous.measurable.exp.ennreal_ofReal

/-- Larger path factors give larger masses. -/
public theorem initialMass_mono {G J : Path → ℝ≥0∞} (h : G ≤ J) :
    initialMass η d v ξ I s u y H G ω ≤ initialMass η d v ξ I s u y H J ω := by
  unfold initialMass
  refine lintegral_mono fun x => ?_
  gcongr with X
  exact h X

/-- The mass is additive on measurable path factors. -/
public theorem initialMass_add (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (hI : MeasurableSet I)
    {G J : Path → ℝ≥0∞} (hG : Measurable G) :
    initialMass η d v ξ I s u y H (G + J) ω =
      initialMass η d v ξ I s u y H G ω + initialMass η d v ξ I s u y H J ω := by
  have hf : Measurable (fun x => ENNReal.ofReal (heatKernel (u - s) (y - x)) *
      (∫⁻ X, G X * ENNReal.ofReal (weight η d v ξ (I ∩ Icc s u) X ω) ∂bridge s u x y) *
      ENNReal.ofReal (Real.exp (H ω x))) :=
    measurable_unnormalized_integrand hd hv hl hξ hI G hG
  have hW : Measurable (fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Icc s u) X ω)) :=
    (Measurability.measurable_weight_path η hd hv hl hξ (hI.inter measurableSet_Icc)
      ((Metric.isBounded_Icc s u).subset inter_subset_right) ω).ennreal_ofReal
  unfold initialMass
  rw [← lintegral_add_left hf]
  refine lintegral_congr fun x => ?_
  have hm : Measurable fun X => G X *
      ENNReal.ofReal (weight η d v ξ (I ∩ Icc s u) X ω) := hG.mul hW
  simp only [Pi.add_apply, add_mul, lintegral_add_left hm, mul_add, add_mul]

/-- Pull a finite constant out of a path factor. -/
public theorem initialMass_const_mul {a : ℝ≥0∞} (ha : a ≠ ⊤) (G : Path → ℝ≥0∞) :
    initialMass η d v ξ I s u y H (fun X => a * G X) ω =
      a * initialMass η d v ξ I s u y H G ω := by
  unfold initialMass
  rw [← lintegral_const_mul' _ _ ha]
  refine lintegral_congr fun x => ?_
  simp_rw [mul_assoc a, lintegral_const_mul' _ _ ha]
  ac_rfl

/-- For positive travel time the vanishing of the initial mass depends only on
the path factor and the free bridge mixture, regardless of the active set. -/
public theorem initialMass_eq_zero_iff_free
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ))
    (hI : MeasurableSet I) (hsu : s < u) (G : Path → ℝ≥0∞) (hG : Measurable G) :
    initialMass η d v ξ I s u y H G ω = 0 ↔
      ∀ᵐ x ∂(volume : Measure Plane), ∀ᵐ X ∂bridge s u x y, G X = 0 := by
  have hf : Measurable fun x => ENNReal.ofReal (heatKernel (u - s) (y - x)) *
      (∫⁻ X, G X * ENNReal.ofReal (weight η d v ξ (I ∩ Icc s u) X ω) ∂bridge s u x y) *
      ENNReal.ofReal (Real.exp (H ω x)) :=
    measurable_unnormalized_integrand hd hv hl hξ hI G hG
  have hW : Measurable (fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Icc s u) X ω)) :=
    (Measurability.measurable_weight_path η hd hv hl hξ (hI.inter measurableSet_Icc)
      ((Metric.isBounded_Icc s u).subset inter_subset_right) ω).ennreal_ofReal
  rw [initialMass, lintegral_eq_zero_iff hf]
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun x => by
    have hk := (ENNReal.ofReal_pos.mpr (HeightHeat.kernel_pos (sub_pos.mpr hsu) (y - x))).ne'
    have hh := (ENNReal.ofReal_pos.mpr (Real.exp_pos (H ω x))).ne'
    simp only [Pi.zero_apply, mul_eq_zero, hk, hh, false_or, or_false]
    have hm : Measurable fun X => G X *
        ENNReal.ofReal (weight η d v ξ (I ∩ Icc s u) X ω) := hG.mul hW
    rw [lintegral_eq_zero_iff hm]
    apply Filter.eventually_congr
    exact Filter.Eventually.of_forall fun X => by
      have hWpos : 0 < ENNReal.ofReal (weight η d v ξ (I ∩ Icc s u) X ω) :=
        ENNReal.ofReal_pos.mpr (Real.exp_pos _)
      simp only [Pi.zero_apply, mul_eq_zero, hWpos.ne', or_false]

end KPZ.DerivativeProof
