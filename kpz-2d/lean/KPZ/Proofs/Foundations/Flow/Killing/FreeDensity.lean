module

public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KPZ.Proofs.Common.GaussianKernels

/-!
# Normalization of the free density

The Gaussian calculation for (5.1), Section 5.1, with the one-position heat-kernel calculation.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.Killing

public theorem measurable_periodized_heat (l : ℝ≥0∞) :
    Measurable (fun p : ℝ × Plane => periodize l (heatKernel p.1) p.2) := by
  let : Countable (lattice l) := (Set.countable_range _).to_subtype
  exact Measurable.tsum fun β =>
    resolvent_measurable_heatKernel.comp (measurable_fst.prodMk (measurable_snd.sub_const (β : Plane)))

public theorem measurable_transferDensity (l : ℝ≥0∞) :
    Measurable (fun p : (ℝ × ℝ) × (Plane × Plane) =>
      transferDensity l p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold transferDensity
  have hm := measurable_periodized_heat l
  exact ((hm.comp ((measurable_fst.snd.sub measurable_fst.fst).prodMk
    (measurable_snd.snd.sub measurable_snd.fst))).mul
    (hm.comp (measurable_fst.fst.prodMk measurable_snd.snd))).div
    (hm.comp (measurable_fst.snd.prodMk measurable_snd.fst))

public theorem transferDensity_nonneg {l : ℝ≥0∞} {r t : ℝ}
    (hr : 0 < r) (hrt : r < t) (z y : Plane) :
    0 ≤ transferDensity l r t z y := by
  have hp {s : ℝ} (hs : 0 ≤ s) (x : Plane) : 0 ≤ periodize l (heatKernel s) x :=
    tsum_nonneg fun _ => resolvent_heatKernel_nonneg hs _
  exact div_nonneg (mul_nonneg (hp (sub_nonneg.mpr hrt.le) _) (hp hr.le _))
    (hp (hr.trans hrt).le _)

private theorem heat_product_cell {l : ℝ≥0∞} (hl : 0 < l) (ha : l.toReal ≠ 0)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) (z : Plane) :
    (∫⁻ y in cell l, ENNReal.ofReal
      (periodize l (heatKernel r) y * periodize l (heatKernel (t - r)) (y - z))) =
      ENNReal.ofReal (periodize l (heatKernel t) z) := by
  let s := t - r
  have hs : 0 < s := sub_pos.mpr hrt
  have ht : 0 < t := hr.trans hrt
  have hrs : r + s = t := by dsimp [s]; ring
  let f : Plane → ℝ := heatKernel r
  let g : Plane → ℝ := fun y => heatKernel s (y - z)
  have f₀ : ∀ y, 0 ≤ f y := resolvent_heatKernel_nonneg hr.le
  have g₀ : ∀ y, 0 ≤ g y := fun _ => resolvent_heatKernel_nonneg hs.le _
  have fm : Measurable (fun y => ENNReal.ofReal (f y)) := by dsimp [f, heatKernel]; fun_prop
  have gm : Measurable (fun y => ENNReal.ofReal (g y)) := by dsimp [g, heatKernel]; fun_prop
  have gs (y : Plane) : Summable (fun β : lattice l => g (y - β)) := by
    simpa only [g, sub_right_comm] using freeHeat_summable ha hs (y - z)
  have hperiod (y : Plane) : periodize l (heatKernel s) (y - z) = periodize l g y := by
    unfold periodize
    simp only [g, sub_right_comm]
  calc
    _ = ∫⁻ y in cell l, moments_periodizeENN l (fun x => ENNReal.ofReal (f x)) y *
        moments_periodizeENN l (fun x => ENNReal.ofReal (g x)) y := by
      apply lintegral_congr
      intro y
      have hp : 0 ≤ periodize l f y := tsum_nonneg fun _ => f₀ _
      change ENNReal.ofReal (periodize l f y * _) = _
      rw [hperiod, ENNReal.ofReal_mul hp,
        moments_periodizeENN_ofReal l f₀ (freeHeat_summable ha hr y),
        moments_periodizeENN_ofReal l g₀ (gs y)]
    _ = ∫⁻ y, ENNReal.ofReal (f y) * moments_periodizeENN l (fun x => ENNReal.ofReal (g x)) y :=
      moments_lintegral_periodize_mul hl fm gm
    _ = ∑' β : lattice l, ENNReal.ofReal (heatKernel t (z - β)) := by
      let : Countable (lattice l) := (Set.countable_range _).to_subtype
      unfold moments_periodizeENN
      simp only [← ENNReal.tsum_mul_left]
      have hsum (β : lattice l) : Measurable (fun y : Plane =>
          ENNReal.ofReal (f y) * ENNReal.ofReal (g (y + β))) :=
        fm.mul (gm.comp (measurable_id.add_const (β : Plane)))
      rw [lintegral_tsum (fun β => (hsum β).aemeasurable)]
      apply tsum_congr
      intro β
      have hterm (y : Plane) :
          ENNReal.ofReal (f y) * ENNReal.ofReal (g (y + β)) =
            ENNReal.ofReal (heatKernel t (z - β)) *
              ENNReal.ofReal (heatKernel (r * s / t) (y - (r / t) • (z - β))) := by
        rw [← ENNReal.ofReal_mul (f₀ _), ← ENNReal.ofReal_mul (resolvent_heatKernel_nonneg ht.le _)]
        congr 1
        change heatKernel r y * heatKernel s (y + β - z) = _
        rw [show y + β - z = y - (z - β) by abel, KPZ.heatKernel_mul_sub hr hs, hrs]
      simp_rw [hterm]
      rw [lintegral_const_mul, KPZ.lintegral_heatKernel_sub_right (div_pos (mul_pos hr hs) ht),
        mul_one]
      unfold heatKernel
      fun_prop
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun _ => resolvent_heatKernel_nonneg ht.le _)
      (freeHeat_summable ha ht z)).symm

public theorem lintegral_transferDensity {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) (z : Plane) :
    (∫⁻ y in cell l, ENNReal.ofReal (transferDensity l r t z y)) = 1 := by
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have hp := freeHeat_periodized_pos ha (hr.trans hrt) z
  have hm : Measurable (fun y => ENNReal.ofReal
      (periodize l (heatKernel r) y * periodize l (heatKernel (t - r)) (y - z))) :=
    (((measurable_periodized_heat l).comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_periodized_heat l).comp (measurable_const.prodMk
        (measurable_id.sub_const z)))).ennreal_ofReal
  simp only [transferDensity, div_eq_inv_mul, mul_comm (periodize l (heatKernel (t - r)) _),
    ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
  rw [lintegral_const_mul _ hm, heat_product_cell hl ha hr hrt, ← ENNReal.ofReal_mul
    (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]

end KPZ.Foundations.Killing
