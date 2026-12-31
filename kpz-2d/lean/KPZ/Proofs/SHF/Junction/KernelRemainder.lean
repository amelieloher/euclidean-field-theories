module

public import KPZ.Proofs.SHF.Junction.KernelRow
import KPZ.Proofs.Sec08.MomentKernels.Relative
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Common.Lattice

/-!
# Lemma 3.2 of the SHF paper: the row norm of `k_t - k⁰_t`

Duhamel's formula at the first time at which the potential acts, (e.duhamel) of
`paper-shf/sections/03-junction.tex` (Section 3.2), summed over the periods: the row norm (`L¹`
plus `√T` times `L²` on the cell) of `∑_β (k_t - k⁰_t)(x, · + β)` is at most
`v Υ ∫ e^{-λs} √(t/(t-s)) (p_{2s} * ρ^l)(x + sα) ds` divided by the time weight.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF

/-- The difference `k_t(x,y) - k⁰_t(x,y)` is the Duhamel remainder (e.duhamel). -/
public theorem junction_kernel_sub_eq (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {t : ℝ} (ht : 0 < t) (x y : Plane) :
    relativeKernel η d v l α t x y - ENNReal.ofReal (heatKernel (2 * t) (y - x - t • α)) =
      ∫⁻ s in Set.Ioo 0 t, ∫⁻ z,
          ENNReal.ofReal (heatKernel (2 * s) (z - x - s • α)) *
          ENNReal.ofReal (periodize l (pairPotential η d v) z) *
          relativeKernel η d v l α (t - s) z y := by
  rw [moments_relative_kernel_duhamel η hd hv hl hdl α ht x y,
    ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

/-- The free kernel is below the kernel: `k⁰_t ≤ k_t` (Feynman–Kac with `w ≥ 0`). -/
public theorem junction_free_le_kernel (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {t : ℝ} (ht : 0 < t) (x y : Plane) :
    ENNReal.ofReal (heatKernel (2 * t) (y - x - t • α)) ≤ relativeKernel η d v l α t x y := by
  rw [moments_relative_kernel_duhamel η hd hv hl hdl α ht x y]
  exact le_self_add

/-- **The row norm of the remainder.** For `0 < t ≤ T ≤ 4` and a bound `U` of the scaled rows up to
the time `T`, the row norm of `∑_β (k_t - k⁰_t)(x, · + β)` satisfies
`rowScale(t) · ‖·‖ ≤ v U ∫_0^t e^{-λs} √(t/(t-s)) (p_{2s} * ρ^l_d)(x + sα) ds`. -/
public theorem junction_remainder_row (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 4 ≤ l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) (lam : ℝ) (T : ℝ) (U : ℝ≥0∞)
    (hU : ∀ t, 0 < t → t ≤ T → ∀ x,
      moments_rowScale lam t * moments_relativeRow η d v l α T t x ≤ U)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : Plane) :
    moments_rowScale lam t * moments_rowNorm (volume.restrict (cell l))
        (ENNReal.ofReal (Real.sqrt T)) (fun y => ∑' β : lattice l,
          (relativeKernel η d v l α t x (y + β) -
            ENNReal.ofReal (heatKernel (2 * t) (y + β - x - t • α)))) ≤
      (ENNReal.ofReal v * U) * ∫⁻ s in Ioo 0 t, moments_rowRatio lam t s *
        resolventHeatAverage η d l s (x + s • α) := by
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 4).trans_le hl
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let ν : Measure Plane := volume.restrict (cell l)
  let w (sz : ℝ × Plane) := ENNReal.ofReal (heatKernel (2 * sz.1) (sz.2 - x - sz.1 • α)) *
    ENNReal.ofReal (periodize l (pairPotential η d v) sz.2)
  have hw : Measurable w := by
    have h1 : Measurable (fun sz : ℝ × Plane =>
        ENNReal.ofReal (heatKernel (2 * sz.1) (sz.2 - x - sz.1 • α))) :=
      (resolvent_measurable_heatKernel.comp ((measurable_fst.const_mul _).prodMk
        ((measurable_snd.sub_const _).sub (measurable_fst.smul measurable_const)))).ennreal_ofReal
    have h2 :=
      (moments_continuous_periodized_pairPotential η (v := v) hd hl₀).measurable.ennreal_ofReal
    exact h1.mul (h2.comp measurable_snd)
  let k (q : ℝ × (Plane × Plane)) := relativeKernel η d v l α q.1 q.2.1 q.2.2
  have hk : Measurable k := moments_relativeKernel_measurable η hd hl₀ α
  let kc (q : ℝ × (Plane × Plane)) := moments_relativeCell η d v l α q.1 q.2.1 q.2.2
  have hkc : Measurable kc := moments_relativeCell_measurable η hd hl₀ α
  let F (sz : ℝ × Plane) (y : Plane) := w sz * moments_relativeCell η d v l α (t - sz.1) sz.2 y
  have hF : Measurable (fun q : (ℝ × Plane) × Plane => F q.1 q.2) := by
    change Measurable (fun q : (ℝ × Plane) × Plane => w q.1 * kc (t - q.1.1, (q.1.2, q.2)))
    exact (hw.comp measurable_fst).mul (hkc.comp ((measurable_fst.fst.const_sub t).prodMk
      (measurable_fst.snd.prodMk measurable_snd)))
  have hD (y : Plane) : (∑' β : lattice l,
      (relativeKernel η d v l α t x (y + β) -
        ENNReal.ofReal (heatKernel (2 * t) (y + β - x - t • α)))) =
        ∫⁻ sz, F sz y ∂μ.prod volume := by
    have hβ (β : lattice l) : Measurable (fun sz : ℝ × Plane =>
        w sz * relativeKernel η d v l α (t - sz.1) sz.2 (y + β)) := by
      change Measurable (fun sz : ℝ × Plane => w sz * k (t - sz.1, (sz.2, y + (β : Plane))))
      exact hw.mul (hk.comp ((measurable_fst.const_sub t).prodMk
        (measurable_snd.prodMk measurable_const)))
    have he (β : lattice l) : relativeKernel η d v l α t x (y + β) -
        ENNReal.ofReal (heatKernel (2 * t) (y + β - x - t • α)) =
        ∫⁻ sz, w sz * relativeKernel η d v l α (t - sz.1) sz.2 (y + β) ∂μ.prod volume := by
      rw [junction_kernel_sub_eq η hd hv hl₀ hdl α ht x (y + β),
        lintegral_prod _ (hβ β).aemeasurable]
    simp_rw [he]
    rw [← lintegral_tsum (fun β => (hβ β).aemeasurable)]
    refine lintegral_congr fun sz => ?_
    rw [ENNReal.tsum_mul_left]
    rfl
  have hN (sz : ℝ × Plane) : moments_rowNorm ν (ENNReal.ofReal (Real.sqrt T)) (F sz) =
      w sz * moments_relativeRow η d v l α T (t - sz.1) sz.2 := by
    have hkm : Measurable (moments_relativeCell η d v l α (t - sz.1) sz.2) := by
      change Measurable (fun y => kc (t - sz.1, (sz.2, y)))
      exact hkc.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact moments_rowNorm_smul _ _ _ hkm
  have hrow := moments_rowNorm_integral_le (μ.prod volume) ν (ENNReal.ofReal (Real.sqrt T)) hF
  simp_rw [hN] at hrow
  let R (p : ℝ × Plane) := moments_relativeRow η d v l α T p.1 p.2
  have hRm : Measurable R := moments_relativeRow_measurable η hd hl₀ α T
  have hme : Measurable (fun p : ℝ × Plane => w p * R (t - p.1, p.2)) :=
    hw.mul (hRm.comp ((measurable_fst.const_sub t).prodMk measurable_snd))
  rw [lintegral_prod _ hme.aemeasurable] at hrow
  simp_rw [hD]
  refine (mul_le_mul' le_rfl hrow).trans ?_
  have hI := junction_interaction_row η hd hv hl α lam T U hU htT x
  simpa only [w, mul_assoc] using hI

end KPZ.SHF
