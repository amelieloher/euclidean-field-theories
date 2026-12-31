module

public import KPZ.Proofs.Sec06.ShortInitial.PositionTests
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.Resolvent.HeatKernel

/-! Free change of law for periodic tests, including the planar limit. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.ShortInitial

variable {l : ℝ≥0∞} {T : ℝ}

public theorem ratio_measurable (l : ℝ≥0∞) (T : ℝ) : Measurable (ratio l T) :=
  (ratio_joint_measurable l).comp (measurable_const.prodMk measurable_id)

public theorem ratio_periodic (hl : 1 ≤ l) (hT : T ∈ Icc 0 1) : IsPeriodic l (ratio l T) := by
  rcases eq_or_lt_of_le (le_top : l ≤ ⊤) with rfl | hlt
  · rintro _ ⟨m, rfl⟩ x
    simp
  · simpa only [IsPeriodic, ratio, ite_eq_left hT, ite_eq_right hlt.ne] using
      (Expansion.shortInitialRatio_data hl hlt hT).2.1

public theorem free_probability (hT : T ∈ Icc 0 1) (i : Fin 4) :
    IsProbabilityMeasure (observationFreeLaw T i) := by
  have ht : 0 < (if i = 0 then 1 + T else 1) := by split <;> linarith only [hT.1]
  constructor
  rw [observationFreeLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact resolvent_lintegral_heatKernel ht

public theorem free_change_nonneg (hl : 1 ≤ l) (hT : T ∈ Icc 0 1)
    {g : Plane → ℝ≥0∞} (hg : Measurable g)
    (hp : ∀ (x : Plane) (β : lattice l), g (x+β) = g x) :
    (∫⁻ y, ENNReal.ofReal (ratio l T y) * g y ∂observationFreeLaw T 0) =
      ∫⁻ y, g y ∂observationFreeLaw T 1 := by
  have hs : 0 < 1 + T := by linarith only [hT.1]
  have hm (s : ℝ) : Measurable (fun x => ENNReal.ofReal (heatKernel s x)) :=
    (resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hrg : Measurable (fun x => ENNReal.ofReal (ratio l T x) * g x) := (ratio_measurable l T).ennreal_ofReal.mul hg
  simp only [observationFreeLaw, ↓reduceIte,
    ite_eq_right (one_ne_zero : (1 : Fin 4) ≠ 0)]
  rw [lintegral_withDensity_eq_lintegral_mul _ (hm _) hrg,
    lintegral_withDensity_eq_lintegral_mul _ (hm _) hg]
  simp only [Pi.mul_apply]
  rcases eq_or_lt_of_le (le_top : l ≤ ⊤) with rfl | hlt
  · apply lintegral_congr
    intro x
    have hpos : 0 < heatKernel (1+T) x := by unfold heatKernel; positivity
    rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le]
    simp only [ratio, ite_eq_left hT, ↓reduceIte, mul_div_cancel₀ _ hpos.ne']
  · rw [Expansion.heat_lintegral_periodic hl hlt hs hrg
        (fun x β => by simp only [ratio_periodic hl hT β β.property x, hp x β]),
      Expansion.heat_lintegral_periodic hl hlt one_pos hg hp]
    apply lintegral_congr
    intro x
    have hpos := freeHeat_periodized_pos
      (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne' hs x
    rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le]
    simp only [ratio, ite_eq_left hT, ite_eq_right hlt.ne, Expansion.shortInitialRatio,
      mul_div_cancel₀ _ hpos.ne']

public theorem free_change (hl : 1 ≤ l) (hT : T ∈ Icc 0 1)
    {f : Plane → ℝ} (hf : Measurable f) (hp : IsPeriodic l f) (hb : ∀ x, |f x| ≤ 1) :
    (∫ x, ratio l T x * f x ∂observationFreeLaw T 0) = ∫ x, f x ∂observationFreeLaw T 1 := by
  let _ := free_probability hT 0
  let _ := free_probability hT 1
  have hi : Integrable f (observationFreeLaw T 1) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))
  have hr : Integrable (fun x => ratio l T x * f x) (observationFreeLaw T 0) := by
    refine Integrable.of_bound ((ratio_measurable l T).mul hf).aestronglyMeasurable 2
      (ae_of_all _ fun x => ?_)
    obtain ⟨hpos, hu⟩ := ratio_pos_le_two hl T x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    exact (mul_le_of_le_one_right hpos.le (hb x)).trans hu
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hr,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  simp_rw [← mul_neg, ENNReal.ofReal_mul (ratio_pos_le_two hl T _).1.le]
  rw [free_change_nonneg hl hT hf.ennreal_ofReal
      (fun x β => by rw [hp β β.property x]),
    free_change_nonneg hl hT (g := fun x => ENNReal.ofReal (-f x)) hf.neg.ennreal_ofReal
      (fun x β => by simp only [hp β β.property x])]

end KPZ.ShortInitial
