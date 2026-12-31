module

public import SigmaModel.Defs.Gap.Vertex
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
public import Mathlib.MeasureTheory.Integral.Layercake

/-! Bounded tests and projection in total variation for GapRatioUpgrade, P2:L6046. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.GapRatioUpgrade

private theorem lintegral_levels {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) {B : ℝ} (hfB : ∀ x, f x ≤ B) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∫⁻ t in Ioc 0 B, μ {x | t < f x} := by
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hf₀) hf.aemeasurable,
    ← Measure.restrict_restrict_of_subset (Ioc_subset_Ioi_self : Ioc (0 : ℝ) B ⊆ Ioi 0),
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  by_cases h : t ≤ B
  · rw [indicator_of_mem (show t ∈ Ioc 0 B from ⟨ht,h⟩)]
  · rw [indicator_of_notMem (show t ∉ Ioc 0 B from fun ht' => h ht'.2)]
    change μ {x | t < f x} = 0
    rw [show {x | t < f x} = ∅ from eq_empty_iff_forall_notMem.mpr
      fun x hx => h ((le_of_lt hx).trans (hfB x)), measure_empty]

/-- Total variation controls integrals of measurable tests taking values in [0,B]. -/
theorem abs_integral_sub_le_of_tv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {B δ : ℝ} (hB : 0 ≤ B) (hfB : ∀ x, f x ≤ B) (hδ : 0 ≤ δ)
    (htv : Bg.tv μ ν ≤ ENNReal.ofReal δ) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ B * δ := by
  have cmp (ξ η : Measure X) [IsFiniteMeasure ξ] [IsFiniteMeasure η]
      (hle : Bg.tv ξ η ≤ ENNReal.ofReal δ) :
      (∫ x, f x ∂ξ) ≤ (∫ x, f x ∂η) + B * δ := by
    let I (m : Measure X) := ∫⁻ x, ENNReal.ofReal (f x) ∂m
    have hfin (m : Measure X) [IsFiniteMeasure m] : I m ≠ ∞ := by
      apply ne_top_of_le_ne_top (b := ENNReal.ofReal B * m univ)
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      · simpa [I, lintegral_const] using
          (lintegral_mono (μ := m) (fun x => ENNReal.ofReal_le_ofReal (hfB x)))
    have he : I ξ ≤ I η + ENNReal.ofReal (B * δ) := by
      change (∫⁻ x, ENNReal.ofReal (f x) ∂ξ) ≤
        (∫⁻ x, ENNReal.ofReal (f x) ∂η) + _
      rw [lintegral_levels ξ hf hf₀ hfB, lintegral_levels η hf hf₀ hfB]
      calc
        _ ≤ ∫⁻ t in Ioc 0 B, η {x | t < f x} + ENNReal.ofReal δ :=
          lintegral_mono fun t => (Bg.TotalVariation.le_iff_event.mp hle _
            (measurableSet_lt measurable_const hf)).1
        _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const,
            Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero,
            ENNReal.ofReal_mul hB, mul_comm (ENNReal.ofReal B)]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hf.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hf.aestronglyMeasurable]
    simpa only [I, ENNReal.toReal_add (hfin η) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg hB hδ)] using
      (ENNReal.toReal_le_toReal (hfin ξ)
        (ENNReal.add_ne_top.mpr ⟨hfin η, ENNReal.ofReal_ne_top⟩)).2 he
  apply abs_le.mpr
  have h₁ := cmp μ ν htv
  have h₂ := cmp ν μ (Bg.TotalVariation.symm μ ν ▸ htv)
  constructor <;> linarith

/-- Restricting both projections of an array can only decrease their joint TV. -/
theorem jointTV_mono {I X : Type*} [MeasurableSpace X]
    (μ : Measure (I → X)) [SFinite μ] {S T U V : Finset I} (hs : S ⊆ U) (ht : T ⊆ V) :
    Gap.jointTV μ S T ≤ Gap.jointTV μ U V := by
  let f (u : U → X) (s : S) := u ⟨s, hs s.2⟩
  let g (v : V → X) (t : T) := v ⟨t, ht t.2⟩
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have hu : Measurable (fun (q : I → X) (x : U) => q x) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hv : Measurable (fun (q : I → X) (x : V) => q x) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have h₁ : (μ.map (fun q => (U.restrict q, V.restrict q))).map (Prod.map f g) =
      μ.map (fun q => (S.restrict q, T.restrict q)) :=
    Measure.map_map (hf.prodMap hg) (hu.prodMk hv)
  have h₂ : ((Gap.marginal μ U).prod (Gap.marginal μ V)).map (Prod.map f g) =
      (Gap.marginal μ S).prod (Gap.marginal μ T) := by
    unfold Gap.marginal
    rw [← Measure.map_prod_map _ _ hf hg, Measure.map_map hf hu, Measure.map_map hg hv]
    rfl
  unfold Gap.jointTV
  rw [← h₁, ← h₂]
  exact Bg.TotalVariation.map _ _ (hf.prodMap hg)

end SigmaModel.GapRatioUpgrade
