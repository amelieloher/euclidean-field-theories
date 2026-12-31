module

public import KPZ.Defs.Mollifier
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import Mathlib.MeasureTheory.Group.LIntegral
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Weak.SmallTorus.HeatBounds

/-!
# Periodic convolution with the cutoff density

Copy of `lean/KPZ/Proofs/Sec08/Resolvent/Convolution.lean` (original paper)
for tori of side `1 ≤ l` in place of `4 ≤ l`, in the namespace `KPZ.SmallTorus` under the
same names, for paper 1, Lemma A.4 (`l.de.pairs`). The
hypothesis on `l` enters only through `KPZ.SmallTorus.resolvent_shifted_heat_bounds`
(`Proofs/Weak/SmallTorus/HeatBounds.lean`), which has the same conclusion for `1 ≤ l`.

The two expressions for the heat average and its two upper bounds are
used in Step 2 of the proof of Lemma 8.4.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.SmallTorus

private theorem resolvent_heat_even (s : ℝ) (x : Plane) :
    heatKernel s (-x) = heatKernel s x := by rw [heatKernel, heatKernel, norm_neg]

public theorem resolvent_periodized_convolution (η : Mollifier) {l : ℝ≥0∞} (hl : 1 ≤ l)
    {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (x : Plane) :
    (∫⁻ y, ENNReal.ofReal (heatKernel (2 * s) y) *
      ENNReal.ofReal (periodize l (rescale d η.autocorr) (x + y))) =
      ∫⁻ y, ENNReal.ofReal (rescale d η.autocorr y) *
        ENNReal.ofReal (periodize l (heatKernel (2 * s)) (x - y)) := by
  let : Countable (lattice l) := KPZ.countable_lattice l
  let p : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (heatKernel (2 * s) x)
  let r : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (rescale d η.autocorr x)
  have hp : Measurable p := ENNReal.measurable_ofReal.comp
    (resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id))
  have hr : Measurable r := (resolvent_continuous_rescale_autocorr η d).measurable.ennreal_ofReal
  have he (y : Plane) :
      ENNReal.ofReal (periodize l (rescale d η.autocorr) (x + y)) =
        ∑' β : lattice l, r (x + y - β) :=
    ENNReal.ofReal_tsum_of_nonneg (fun _ => resolvent_rescale_autocorr_nonneg η _)
      (resolvent_summable_autocorr η hd (x + y))
  have he' (y : Plane) :
      ENNReal.ofReal (periodize l (heatKernel (2 * s)) (x - y)) =
        ∑' β : lattice l, p (x - y - β) :=
    ENNReal.ofReal_tsum_of_nonneg (fun _ => resolvent_heatKernel_nonneg (by positivity) _)
      (resolvent_shifted_heat_bounds hl hs (x - y)).1
  simp_rw [he, he', ← ENNReal.tsum_mul_left]
  have hm (β : lattice l) : Measurable (fun y => p y * r (x + y - β)) :=
    hp.mul (hr.comp ((measurable_const.add measurable_id).sub_const _))
  have hm' (β : lattice l) : Measurable (fun y => r y * p (x - y - β)) :=
    hr.mul (hp.comp ((measurable_const.sub measurable_id).sub_const _))
  rw [lintegral_tsum (fun β => (hm β).aemeasurable),
    lintegral_tsum (fun β => (hm' β).aemeasurable)]
  apply tsum_congr
  intro β
  conv_rhs => rw [← lintegral_add_right_eq_self _ (x - (β : Plane))]
  apply lintegral_congr
  intro y
  have h₁ : y + (x - (β : Plane)) = x + y - β := by abel
  have h₂ : x - (y + (x - (β : Plane))) - β = -y := by abel
  rw [h₂, h₁]
  change p y * r (x + y - β) = r (x + y - β) * ENNReal.ofReal (heatKernel (2 * s) (-y))
  rw [resolvent_heat_even, mul_comm]

public theorem resolvent_periodized_convolution_le (η : Mollifier) {l : ℝ≥0∞} (hl : 1 ≤ l)
    {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (hdl : ENNReal.ofReal d ≤ l) (x : Plane) :
    (∫⁻ y, ENNReal.ofReal (heatKernel (2 * s) y) *
      ENNReal.ofReal (periodize l (rescale d η.autocorr) (x + y))) ≤
      ENNReal.ofReal (min (rescale d η.autocorr 0)
        (1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1)) := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  rw [ENNReal.ofReal_min]
  apply le_min
  · calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (heatKernel (2 * s) y) *
          ENNReal.ofReal (rescale d η.autocorr 0) := by
        apply lintegral_mono
        intro y
        change _ * ENNReal.ofReal (periodize l (rescale d η.autocorr) (x + y)) ≤
          ENNReal.ofReal (heatKernel (2 * s) y) * ENNReal.ofReal (rescale d η.autocorr 0)
        have h := (resolvent_periodize_autocorr_bounds η hd hl₀ hdl (x + y)).2
        gcongr
      _ = _ := by
        have hm : Measurable (fun y : Plane => ENNReal.ofReal (heatKernel (2 * s) y)) :=
          ENNReal.measurable_ofReal.comp
            (resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_mul_const _ hm,
          resolvent_lintegral_heatKernel (by positivity : 0 < 2 * s), one_mul]
  · rw [resolvent_periodized_convolution η hl hd hs]
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (rescale d η.autocorr y) *
          ENNReal.ofReal (1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1) := by
        apply lintegral_mono
        intro y
        change _ * ENNReal.ofReal (periodize l (heatKernel (2 * s)) (x - y)) ≤
          ENNReal.ofReal (rescale d η.autocorr y) *
            ENNReal.ofReal (1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1)
        have h := (resolvent_shifted_heat_bounds hl hs (x - y)).2
        gcongr
      _ = _ := by
        rw [lintegral_mul_const _ (resolvent_continuous_rescale_autocorr η d).measurable.ennreal_ofReal,
          resolvent_lintegral_rescale_autocorr η hd, one_mul]

end KPZ.SmallTorus
