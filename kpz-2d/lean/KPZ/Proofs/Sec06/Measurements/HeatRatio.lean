module

import KPZ.Proofs.Common.TorusNeighborhoods
public import KPZ.Defs.Observations
import KPZ.Proofs.Sec05.ContactSquare.HeatRatio
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Common.CellDecomposition

/-! The period-one heat test for the logarithm in Step 4 of the proof of Proposition 6.11. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.MeasurementExpansion

open Foundations

/-- Ratio of the periodised heat kernels at times one and two. -/
@[expose] public def heatRatio (x : Plane) : ℝ :=
  periodize 1 (heatKernel 1) x / periodize 1 (heatKernel 2) x

private theorem heat_measurable (s : ℝ) : Measurable (periodize 1 (heatKernel s)) := by
  let : Countable (lattice (1 : ℝ≥0∞)) := (Set.countable_range _).to_subtype
  exact Measurable.tsum fun β =>
    ((show Continuous (heatKernel s) by unfold heatKernel; fun_prop).measurable.comp
      (measurable_id.sub_const (β : Plane)))

private theorem heat_periodic {s : ℝ} (hs : 0 < s) : IsPeriodic 1 (periodize 1 (heatKernel s)) := by
  intro b hb x
  have hn (z : Plane) : 0 ≤ heatKernel s z := (HeightHeat.kernel_pos hs _).le
  have he (z : Plane) :=
    moments_periodizeENN_ofReal 1 hn (freeHeat_summable (l := 1) (by simp) hs z)
  have heq : ENNReal.ofReal (periodize 1 (heatKernel s) (x + b)) =
      ENNReal.ofReal (periodize 1 (heatKernel s) x) := by
    rw [he, he]
    exact moments_periodizeENN_add_lattice 1 _ x ⟨b, hb⟩
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => hn _) (tsum_nonneg fun _ => hn _)).mp heq

public theorem heatRatio_properties :
    Measurable heatRatio ∧ IsPeriodic 1 heatRatio ∧
      ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ x, c ≤ heatRatio x ∧ heatRatio x ≤ C := by
  refine ⟨(heat_measurable 1).div (heat_measurable 2), ?_, ?_⟩
  · intro b hb x
    unfold heatRatio
    rw [heat_periodic one_pos b hb x, heat_periodic (by norm_num : (0 : ℝ) < 2) b hb x]
  obtain ⟨M, hM, h⟩ := ContactSquare.abs_log_torusHeat_ratio_le 1
  refine ⟨Real.exp (-2*M), Real.exp (2*M), Real.exp_pos _, Real.one_le_exp_iff.mpr (by positivity), ?_⟩
  intro x
  let X : Fin 1 → Plane := fun _ => x
  obtain ⟨_, _, hlog⟩ := h (l := 1) le_rfl ENNReal.one_lt_top
    (s := 1) (t := 2) le_rfl (by norm_num) (Or.inl (by norm_num)) (R := 1) (ε := 0)
    zero_le_one X X (fun _ => KPZ.torusNorm_one_le_one x) (by simp)
  have hp : 0 < heatRatio x := div_pos
    (freeHeat_periodized_pos (l := 1) (by simp) one_pos _)
    (freeHeat_periodized_pos (l := 1) (by simp) (by norm_num) _)
  have hb : |Real.log (heatRatio x)| ≤ 2*M := by
    simp only [torusHeat, Fin.prod_univ_one, X] at hlog
    rw [show periodize 1 (heatKernel 2) x / periodize 1 (heatKernel 1) x = (heatRatio x)⁻¹ by
      simp only [heatRatio, inv_div], Real.log_inv, abs_neg] at hlog
    convert hlog using 1
    ring
  obtain ⟨h₁, h₂⟩ := abs_le.mp hb
  exact ⟨(Real.exp_le_exp.mpr (by linarith : -2*M ≤ Real.log (heatRatio x))).trans_eq
    (Real.exp_log hp),
    (Real.exp_log hp).symm.trans_le (Real.exp_le_exp.mpr h₂)⟩

private theorem periodic_heat_integral {s : ℝ} (hs : 0 < s) {g : Plane → ℝ}
    (hm : Measurable g) (hp : IsPeriodic 1 g) (_hn : ∀ x, 0 ≤ g x) :
    (∫⁻ y, ENNReal.ofReal (heatKernel s y * g y)) =
      ∫⁻ y in cell (1 : ℝ≥0∞), ENNReal.ofReal (periodize 1 (heatKernel s) y * g y) := by
  let f (y : Plane) := ENNReal.ofReal (heatKernel s y * g y)
  have hf : Measurable f := (((show Continuous (heatKernel s) by unfold heatKernel; fun_prop).measurable).mul hm).ennreal_ofReal
  rw [← KPZ.lintegral_cell_tsum_translate (l := 1) (by norm_num) hf]
  apply lintegral_congr
  intro y
  have he (β : lattice (1 : ℝ≥0∞)) :
      f (y + β) = ENNReal.ofReal (heatKernel s (y+β)) * ENNReal.ofReal (g y) := by
    change ENNReal.ofReal (heatKernel s (y+β) * g (y+β)) = _
    rw [hp _ β.2 y, ENNReal.ofReal_mul (HeightHeat.kernel_pos hs _).le]
  simp only [he, ENNReal.tsum_mul_right]
  change moments_periodizeENN 1 (fun z => ENNReal.ofReal (heatKernel s z)) y *
    ENNReal.ofReal (g y) = _
  rw [← moments_periodizeENN_ofReal 1 (fun z => (HeightHeat.kernel_pos hs z).le)
    (freeHeat_summable (l := 1) (by simp) hs y)]
  exact (ENNReal.ofReal_mul (tsum_nonneg fun _ => (HeightHeat.kernel_pos hs _).le)).symm

private theorem heat_ratio_average {g : Plane → ℝ} (hm : Measurable g)
    (hp : IsPeriodic 1 g) (hn : ∀ x, 0 ≤ g x) :
    (∫⁻ y, ENNReal.ofReal (heatKernel 2 y * (heatRatio y * g y))) =
      ∫⁻ y, ENNReal.ofReal (heatKernel 1 y * g y) := by
  obtain ⟨hfm, hfp, c, _, hc, _, hfb⟩ := heatRatio_properties
  rw [periodic_heat_integral (by norm_num : (0 : ℝ) < 2) (g := fun y => heatRatio y * g y) (hfm.mul hm)
    (fun b hb x => by change heatRatio (x+b) * g (x+b) = _; rw [hfp b hb x, hp b hb x])
    (fun x => mul_nonneg (hc.le.trans (hfb x).1) (hn x)),
    periodic_heat_integral one_pos hm hp hn]
  apply lintegral_congr
  intro y
  congr 1
  unfold heatRatio
  field_simp [(freeHeat_periodized_pos (l := 1) (by simp) (by norm_num : (0 : ℝ) < 2) y).ne']

public theorem heatRatio_free_mean :
    (∫ y, heatRatio y ∂observationFreeLaw 1 (0 : Fin 4)) = 1 := by
  obtain ⟨hfm, _, c, C, hc, _, hfb⟩ := heatRatio_properties
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => hc.le.trans (hfb x).1) hfm.aestronglyMeasurable]
  have hden : Measurable (fun x => ENNReal.ofReal (heatKernel 2 x)) :=
    (show Continuous (heatKernel 2) by unfold heatKernel; fun_prop).measurable.ennreal_ofReal
  simp only [observationFreeLaw, show (1 + 1 : ℝ) = 2 by norm_num]
  change (∫⁻ y, ENNReal.ofReal (heatRatio y) ∂volume.withDensity
      (fun x => ENNReal.ofReal (heatKernel 2 x))).toReal = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hden hfm.ennreal_ofReal]
  have hh (y : Plane) : ENNReal.ofReal (heatKernel 2 y) * ENNReal.ofReal (heatRatio y) =
      ENNReal.ofReal (heatKernel 2 y * (heatRatio y * (fun _ : Plane => (1 : ℝ)) y)) := by
    simp only [mul_one, ENNReal.ofReal_mul (HeightHeat.kernel_pos (s := 2) (by norm_num) y).le]
  simp only [Pi.mul_apply, hh]
  rw [heat_ratio_average (g := fun _ => 1) measurable_const (fun _ _ _ => rfl) (fun _ => zero_le_one)]
  simp only [mul_one]
  rw [resolvent_lintegral_heatKernel one_pos, ENNReal.toReal_one]

public theorem heatRatio_log {h : Height} (hh : IsPeriodic 1 h) :
    Real.log (∫ y, heatRatio y ∂maximiser 2 h 0) = smoothedHeight 1 h 0 - smoothedHeight 2 h 0 := by
  obtain ⟨hfm, _, c, C, hc, _, hfb⟩ := heatRatio_properties
  obtain ⟨K, hK⟩ := KPZ.Foundations.Tools.bounded_of_periodic (by norm_num) ENNReal.one_lt_top (h
    := h) hh
  have hhm := h.continuous.measurable
  let b := smoothedHeight 2 h 0
  let g (y : Plane) := Real.exp (h y - b)
  have hg : Measurable g := (hhm.sub_const b).exp
  have hgp : IsPeriodic 1 g := fun z hz y => congrArg (fun r : ℝ => Real.exp (r-b)) (hh z hz y)
  have hgn (y : Plane) : 0 ≤ g y := (Real.exp_pos _).le
  have hden : Measurable (fun y => ENNReal.ofReal (heatKernel 2 (0-y) * g y)) :=
    (((show Continuous (heatKernel 2) by unfold heatKernel; fun_prop).measurable.comp
      (measurable_const.sub measurable_id)).mul hg).ennreal_ofReal
  have he : (∫ y, heatRatio y ∂maximiser 2 h 0) =
      (∫ y, heatKernel 1 (0-y) * Real.exp (h y)) * Real.exp (-b) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => hc.le.trans (hfb y).1) hfm.aestronglyMeasurable]
    change (∫⁻ y, ENNReal.ofReal (heatRatio y) ∂volume.withDensity
      (fun y => ENNReal.ofReal (heatKernel 2 (0-y) * g y))).toReal = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hden hfm.ennreal_ofReal]
    have h₁ (y : Plane) : heatKernel 2 (0-y) = heatKernel 2 y := by simp only [heatKernel, zero_sub, norm_neg]
    have h₂ (y : Plane) : heatKernel 1 (0-y) = heatKernel 1 y := by simp only [heatKernel, zero_sub, norm_neg]
    have hh' (y : Plane) : ENNReal.ofReal (heatKernel 2 (0-y) * g y) * ENNReal.ofReal (heatRatio y) =
        ENNReal.ofReal (heatKernel 2 y * (heatRatio y * g y)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (HeightHeat.kernel_pos (s := 2) (by norm_num) _).le (hgn y)),
        h₁]
      congr 1
      ring
    simp only [Pi.mul_apply, hh']
    rw [heat_ratio_average hg hgp hgn]
    have hconv (y : Plane) : heatKernel 1 y * g y =
        (heatKernel 1 (0-y) * Real.exp (h y)) * Real.exp (-b) := by
      rw [h₂]
      simp only [g, sub_eq_add_neg, Real.exp_add, mul_assoc]
    simp_rw [hconv]
    have hi := HeightHeat.average_integrable one_pos hhm (fun y => (le_abs_self _).trans (hK y)) 0
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const _) (ae_of_all _ fun y =>
      mul_nonneg (mul_nonneg (HeightHeat.kernel_pos one_pos _).le (Real.exp_pos _).le)
        (Real.exp_pos _).le), integral_mul_const, ENNReal.toReal_ofReal]
    exact mul_nonneg (integral_nonneg fun y => mul_nonneg (HeightHeat.kernel_pos one_pos _).le (Real.exp_pos _).le)
      (Real.exp_pos _).le
  rw [he, Real.log_mul (HeightHeat.average_pos one_pos hhm
    (fun y => (le_abs_self _).trans (hK y)) 0).ne' (Real.exp_ne_zero _), Real.log_exp]
  rfl

end KPZ.MeasurementExpansion
