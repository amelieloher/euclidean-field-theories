module

public import KPZ.Defs.Plane
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec05.Trial.Transfer
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity
import KPZ.Proofs.Common.CellDecomposition

/-! Scaling and cell integrals of the free heat density. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Contraction

public theorem heat_rescale {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : Plane) :
    heatKernel t (a • x) = (a ^ 2)⁻¹ * heatKernel (t / a ^ 2) x := by
  have ha₂ : a ^ 2 ≠ 0 := pow_ne_zero _ ha.ne'
  unfold heatKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have he : -(a * ‖x‖) ^ 2 / (2 * t) = -‖x‖ ^ 2 / (2 * (t / a ^ 2)) := by
    field_simp
  rw [he]
  field_simp [Real.pi_ne_zero, ht.ne']

private def scaleLattice (l : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    lattice (l / ENNReal.ofReal a) ≃ lattice l where
  toFun β := ⟨a • (β : Plane), by
    obtain ⟨m, hm⟩ := β.property
    refine ⟨m, ?_⟩
    rw [← hm, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, smul_smul]
    field_simp⟩
  invFun β := ⟨a⁻¹ • (β : Plane), by
    obtain ⟨m, hm⟩ := β.property
    refine ⟨m, ?_⟩
    rw [← hm, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, smul_smul]
    field_simp⟩
  left_inv β := Subtype.ext (by
    change a⁻¹ • a • (β : Plane) = β
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul])
  right_inv β := Subtype.ext (by
    change a • a⁻¹ • (β : Plane) = β
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul])

public theorem periodized_heat_rescale (l : ℝ≥0∞) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (x : Plane) :
    periodize l (heatKernel t) (a • x) =
      (a^2)⁻¹ * periodize (l / ENNReal.ofReal a) (heatKernel (t / a^2)) x := by
  unfold periodize
  rw [← (scaleLattice l ha).tsum_eq, ← tsum_mul_left]
  congr 1
  funext β
  change heatKernel t (a • x - a • (β : Plane)) = _
  rw [← smul_sub, heat_rescale ha ht]

public theorem periodicHeat_measurable (l : ℝ≥0∞) (t : ℝ) :
    Measurable (periodize l (heatKernel t)) := by
  let : Countable (lattice l) := (Set.countable_range _).to_subtype
  exact Measurable.tsum fun β =>
    resolvent_measurable_heatKernel.comp (measurable_const.prodMk (measurable_id.sub_const _))

public theorem periodicHeat_mass {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {t : ℝ} (ht : 0 < t) (z : Plane) :
    (∫⁻ y in cell l, ENNReal.ofReal (periodize l (heatKernel t) (y-z))) = 1 := by
  have ha := ENNReal.toReal_pos hl.ne' hlt.ne
  let f := fun y : Plane => heatKernel t (y-z)
  have hf : Measurable (fun y => ENNReal.ofReal (f y)) :=
    (resolvent_measurable_heatKernel.comp (measurable_const.prodMk
      (measurable_id.sub_const _))).ennreal_ofReal
  have he (y : Plane) : periodize l (heatKernel t) (y-z) = periodize l f y := by
    unfold periodize
    simp only [f, sub_right_comm]
  have hf₀ (y : Plane) : 0 ≤ f y := resolvent_heatKernel_nonneg ht.le _
  have hs (y : Plane) : Summable (fun β : lattice l => f (y-β)) := by
    simpa only [f, sub_right_comm] using freeHeat_summable ha.ne' ht (y-z)
  simp_rw [he, fun y => moments_periodizeENN_ofReal l hf₀ (hs y)]
  change (∫⁻ y in cell l, ∑' β : lattice l, ENNReal.ofReal (f (y + β))) = 1
  rw [KPZ.lintegral_cell_tsum_translate hl hf]
  simpa only [f, Function.comp_def, sub_eq_add_neg] using
    ((measurePreserving_add_right volume (-z)).lintegral_comp
      (f := fun y : Plane => ENNReal.ofReal (heatKernel t y)) (by unfold heatKernel; fun_prop)).trans
      (resolvent_lintegral_heatKernel ht)

public theorem periodicHeat_cell_comp {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) (z : Plane) :
    (∫⁻ y in cell l, ENNReal.ofReal (periodize l (heatKernel (t-r)) (y-z)) *
      ENNReal.ofReal (periodize l (heatKernel r) y)) =
      ENNReal.ofReal (periodize l (heatKernel t) z) := by
  let d : Plane → ℝ := transferDensity l r t z
  let C := periodize l (heatKernel t) z
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have hC : 0 < C := freeHeat_periodized_pos ha (hr.trans hrt) _
  have hm : Measurable (fun y : Plane => ENNReal.ofReal (d y)) := by
    have hg : Measurable (fun y : Plane => ((r,t),(z,y))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    exact ((KPZ.Foundations.Killing.measurable_transferDensity l).comp hg).ennreal_ofReal
  calc
    _ = ∫⁻ y in cell l, ENNReal.ofReal C * ENNReal.ofReal (d y) := by
      apply lintegral_congr
      intro y
      let A := periodize l (heatKernel (t-r)) (y-z)
      let B := periodize l (heatKernel r) y
      have hA : 0 ≤ A := (freeHeat_periodized_pos ha (sub_pos.mpr hrt) _).le
      change ENNReal.ofReal A * ENNReal.ofReal B = ENNReal.ofReal C * ENNReal.ofReal (d y)
      have hd : d y = A * B / C := rfl
      rw [hd, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hC.le, mul_comm C,
        div_mul_cancel₀ _ hC.ne']
    _ = _ := by
      rw [lintegral_const_mul _ hm]
      change _ * (∫⁻ y in cell l, ENNReal.ofReal (transferDensity l r t z y)) = _
      rw [KPZ.Foundations.Killing.lintegral_transferDensity hl hlt hr hrt, mul_one]

end KPZ.Contraction
