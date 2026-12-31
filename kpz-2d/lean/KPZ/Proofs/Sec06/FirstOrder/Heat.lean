module

public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.BlockKernel
import Mathlib.MeasureTheory.Group.LIntegral
import KPZ.Proofs.Common.Lattice

/-!
# The free cross bracket

The two planar heat averages in the cross bracket combine before the lattice sum
is moved to the heat kernel, as in the proof of Lemma 6.9.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.FirstOrder

open Foundations.HeightHeat

private theorem heat_even (s : ℝ) (z : Plane) :
    heatKernel s (-z) = heatKernel s z := by simp only [heatKernel, norm_neg]

private theorem convolution_lintegral (η : Mollifier) {l : ℝ≥0∞}
    (hl : l.toReal ≠ 0) {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (x : Plane) :
    (∫⁻ y, ENNReal.ofReal (heatKernel s y) *
      ENNReal.ofReal (periodize l (rescale d η.autocorr) (x + y))) =
      ∫⁻ y, ENNReal.ofReal (rescale d η.autocorr y) *
        ENNReal.ofReal (periodize l (heatKernel s) (x - y)) := by
  let : Countable (lattice l) := KPZ.countable_lattice l
  let p : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (heatKernel s x)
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
      ENNReal.ofReal (periodize l (heatKernel s) (x - y)) =
        ∑' β : lattice l, p (x - y - β) :=
    ENNReal.ofReal_tsum_of_nonneg (fun _ => resolvent_heatKernel_nonneg hs.le _)
      (freeHeat_summable hl hs (x - y))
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
  change p y * r (x + y - β) = r (x + y - β) * ENNReal.ofReal (heatKernel s (-y))
  rw [heat_even, mul_comm]

public theorem free_crossBracket (η : Mollifier) {l : ℝ≥0∞} (hl : 0 < l)
    (hlt : l < ⊤) {d s : ℝ} (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l)
    (hs : 0 < s) (y : Plane) :
    let w := periodize l (rescale d η.autocorr)
    (∫ a, heatKernel s (0 - a) * (∫ b, heatKernel s (y - b) * w (a - b))) =
      ∫ z, rescale d η.autocorr z * periodize l (heatKernel (2 * s)) (y - z) := by
  dsimp only
  let w := periodize l (rescale d η.autocorr)
  have hw : Continuous w := resolvent_continuous_periodize_autocorr η hd hl
  have hw0 (z : Plane) : 0 ≤ w z :=
    (resolvent_periodize_autocorr_bounds η hd hl hdl z).1
  have hwB (z : Plane) : |w z| ≤ rescale d η.autocorr 0 := by
    rw [abs_of_nonneg (hw0 z)]
    exact (resolvent_periodize_autocorr_bounds η hd hl hdl z).2
  have hinner (a : Plane) :
      (∫ b, heatKernel s (y - b) * w (a - b)) = heatAverage s w (a - y) := by
    unfold heatAverage
    rw [← integral_sub_left_eq_self (fun b => heatKernel s (y - b) * w (a - b)) volume a]
    apply integral_congr_ae
    refine ae_of_all _ (fun b => ?_)
    dsimp only
    rw [sub_sub_cancel, show y - (a - b) = -(a - y - b) by abel, heat_even]
  change (∫ a, heatKernel s (0 - a) * (∫ b, heatKernel s (y - b) * w (a - b))) = _
  simp_rw [hinner]
  rw [← integral_add_right_eq_self (fun a => heatKernel s (0 - a) * heatAverage s w (a - y)) y]
  simp only [add_sub_cancel_left, zero_sub, heat_even, add_comm _ y]
  have hcomp : (∫ a, heatKernel s (y + a) * heatAverage s w a) =
      heatAverage (2 * s) w (-y) := by
    have hc := heatAverage_comp hw.measurable hwB hs hs (-y)
    rw [show s + s = 2 * s by ring] at hc
    unfold heatAverage at hc ⊢
    convert hc using 1
    apply integral_congr_ae
    refine ae_of_all _ fun a => ?_
    dsimp only
    rw [show y + a = -(-y - a) by abel, heat_even]
  rw [hcomp, heatAverage]
  rw [← integral_add_right_eq_self (fun a => heatKernel (2 * s) (-y - a) * w a) (-y)]
  simp only [show ∀ a : Plane, -y - (a + -y) = -a from fun a => by abel, heat_even]
  have hEven (z : Plane) : w (-z) = w z := resolvent_periodize_autocorr_even η d l z
  rw [← integral_neg_eq_self (fun a => heatKernel (2 * s) a * w (a + -y))]
  simp only [heat_even, ← neg_add, hEven]
  let f : Plane → ℝ := fun a => heatKernel (2 * s) a * w (y + a)
  let g : Plane → ℝ := fun z => rescale d η.autocorr z * periodize l (heatKernel (2 * s)) (y - z)
  have hfi : Integrable f := by
    simp only [f]
    refine ((kernel_integrable (show 0 < 2 * s by positivity) 0).mul_const
      (rescale d η.autocorr 0)).mono' ?_ (ae_of_all _ fun a => ?_)
    · exact ((resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id)).mul
        (hw.measurable.comp (measurable_const.add measurable_id))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, heat_even,
        abs_of_nonneg (kernel_pos (by positivity : 0 < 2 * s) _).le]
      exact mul_le_mul_of_nonneg_left (hwB _) (kernel_pos (by positivity : 0 < 2 * s) _).le
  have hf0 (a : Plane) : 0 ≤ f a := mul_nonneg (kernel_pos (by positivity : 0 < 2 * s) _).le (hw0 _)
  have hg0 (a : Plane) : 0 ≤ g a := mul_nonneg (resolvent_rescale_autocorr_nonneg η _)
    (tsum_nonneg fun _ => (kernel_pos (by positivity : 0 < 2 * s) _).le)
  have hgm : Measurable g := by
    let : Countable (lattice l) := KPZ.countable_lattice l
    refine (resolvent_continuous_rescale_autocorr η d).measurable.mul (Measurable.tsum fun β => ?_)
    exact resolvent_measurable_heatKernel.comp
      (measurable_const.prodMk ((measurable_const.sub measurable_id).sub_const (β : Plane)))
  have he : (∫⁻ a, ENNReal.ofReal (f a)) = ∫⁻ a, ENNReal.ofReal (g a) := by
    simpa only [f, g, ENNReal.ofReal_mul (kernel_pos (by positivity : 0 < 2 * s) _).le,
      ENNReal.ofReal_mul (resolvent_rescale_autocorr_nonneg η _)] using
      convolution_lintegral η (ENNReal.toReal_pos hl.ne' hlt.ne).ne' hd
        (show 0 < 2 * s by positivity) y
  have hgi : Integrable g := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]
    rw [← he]
    exact (ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0)) ▸ ENNReal.ofReal_lt_top
  simp only [add_comm _ y]
  change (∫ a, f a) = ∫ a, g a
  exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf0) (integral_nonneg hg0) |>.mp
    ((ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0)).trans
      (he.trans (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)).symm))

end KPZ.FirstOrder
