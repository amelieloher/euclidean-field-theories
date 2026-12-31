module

public import KPZ.Proofs.Sec08.MomentKernels.HeatCell
public import KPZ.Defs.Sec08
import KPZ.Proofs.Sec08.MomentKernels.Relative
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Common.Lattice

/-!
# The Duhamel inequality for the row norms

The planar first-interaction equation gives the cell (L^1+L^2) inequality in
Step 4 of the proof of Lemma 8.4.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

/-- The nonnegative periodised relative kernel. -/
@[expose] public noncomputable def moments_relativeCell (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (α : Plane) (t : ℝ) (x y : Plane) : ℝ≥0∞ :=
  moments_periodizeENN l (relativeKernel η d v l α t x) y

/-- The sum of the mass and the cell (L^2) seminorm of the relative kernel. -/
@[expose] public noncomputable def moments_relativeRow (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (α : Plane) (T t : ℝ) (x : Plane) : ℝ≥0∞ :=
  moments_rowNorm (volume.restrict (cell l)) (ENNReal.ofReal (Real.sqrt T))
    (moments_relativeCell η d v l α t x)

public theorem moments_relativeCell_measurable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (α : Plane) :
    Measurable (fun p : ℝ × (Plane × Plane) => moments_relativeCell η d v l α p.1 p.2.1 p.2.2) := by
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  let k (p : ℝ × (Plane × Plane)) := relativeKernel η d v l α p.1 p.2.1 p.2.2
  have hk : Measurable k := moments_relativeKernel_measurable η hd hl α
  have hm (β : lattice l) : Measurable (fun p : ℝ × (Plane × Plane) =>
      k (p.1, p.2.1, p.2.2 + β)) :=
    hk.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.add_const _)))
  change Measurable (fun p : ℝ × (Plane × Plane) => ∑' β : lattice l, k (p.1, p.2.1, p.2.2 + β))
  exact Measurable.tsum hm

public theorem moments_relativeRow_measurable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (α : Plane) (T : ℝ) :
    Measurable (fun p : ℝ × Plane => moments_relativeRow η d v l α T p.1 p.2) := by
  let k (p : ℝ × (Plane × Plane)) := moments_relativeCell η d v l α p.1 p.2.1 p.2.2
  have hk : Measurable k := moments_relativeCell_measurable η hd hl α
  let F (p : (ℝ × Plane) × Plane) := k (p.1.1, p.1.2, p.2)
  have hm : Measurable F :=
    hk.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let μ : Measure Plane := volume.restrict (cell l)
  change Measurable (fun p : ℝ × Plane => (∫⁻ y, F (p, y) ∂μ) +
    ENNReal.ofReal (Real.sqrt T) * (∫⁻ y, F (p, y) ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ))
  exact (hm.lintegral_prod_right' (ν := μ)).add
    ((((hm.pow_const (2 : ℕ)).lintegral_prod_right' (ν := μ)).pow_const _).const_mul _)

public theorem moments_relativeRow_gaussian_bound (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 4 ≤ l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {T t : ℝ} (ht : 0 < t) (htT : t ≤ T) (ht₄ : t ≤ 4) (x : Plane) :
    moments_relativeRow η d v l α T t x ≤
      ENNReal.ofReal (Real.exp (v * rescale d η.autocorr 0 * t) * (5 * Real.sqrt T / Real.sqrt t)) := by
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 4).trans_le hl
  let W := ENNReal.ofReal (Real.exp (v * rescale d η.autocorr 0 * t))
  let p (y : Plane) := moments_cellHeat l (2 * t) (y - (x + t • α))
  have hp0 : Measurable (fun y : Plane => ENNReal.ofReal (heatKernel (2 * t) y)) :=
    (resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hm : Measurable p := (moments_periodizeENN_measurable l hp0).comp (measurable_id.sub_const _)

  have he (y : Plane) : moments_relativeCell η d v l α t x y ≤ W * p y := by
    change (∑' β : lattice l, relativeKernel η d v l α t x (y + β)) ≤
      W * ∑' β : lattice l, ENNReal.ofReal (heatKernel (2 * t) (y - (x + t • α) + β))
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro β
    rw [show y - (x + t • α) + β = y + β - x - t • α by abel]
    exact moments_relative_kernel_le η hd hv hl₀ hdl α ht x (y + β)
  unfold moments_relativeRow
  refine (moments_rowNorm_mono _ _ he).trans ?_
  rw [moments_rowNorm_smul _ _ W hm, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul' le_rfl (moments_free_rowNorm_bound hl ht ht₄ htT _)

private noncomputable def moments_rowInteraction (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (α x : Plane) (s : ℝ) (z : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel (2 * s) (z - x - s • α)) *
    ENNReal.ofReal (periodize l (pairPotential η d v) z)

private theorem moments_rowInteraction_measurable (η : Mollifier) {d v : ℝ}
    {l : ℝ≥0∞} (hd : 0 < d) (hl₀ : 0 < l) (α x : Plane) :
    Measurable (fun sz : ℝ × Plane => moments_rowInteraction η d v l α x sz.1 sz.2) := by
  have harg : Measurable (fun sz : ℝ × Plane => (2 * sz.1, sz.2 - x - sz.1 • α)) :=
    (measurable_fst.const_mul _).prodMk ((measurable_snd.sub_const _).sub
      (measurable_fst.smul measurable_const))
  exact (resolvent_measurable_heatKernel.comp harg).ennreal_ofReal.mul
    (((moments_continuous_periodized_pairPotential η hd hl₀).measurable.comp
      measurable_snd).ennreal_ofReal)

private theorem moments_relativeCell_duhamel (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl₀ : 0 < l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {t : ℝ} (ht : 0 < t) (x y : Plane) :
    moments_relativeCell η d v l α t x y =
      moments_cellHeat l (2 * t) (y - (x + t • α)) +
        ∫⁻ sz : ℝ × Plane, moments_rowInteraction η d v l α x sz.1 sz.2 *
          moments_relativeCell η d v l α (t - sz.1) sz.2 y
          ∂((volume.restrict (Ioo 0 t)).prod volume) := by
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let p (y : Plane) := moments_cellHeat l (2 * t) (y - (x + t • α))
  let w := moments_rowInteraction η d v l α x
  let F (sz : ℝ × Plane) (y : Plane) :=
    w sz.1 sz.2 * moments_relativeCell η d v l α (t - sz.1) sz.2 y
  have hm := moments_rowInteraction_measurable (v := v) η hd hl₀ α x
  let k (q : ℝ × (Plane × Plane)) := relativeKernel η d v l α q.1 q.2.1 q.2.2
  have hKm : Measurable k := moments_relativeKernel_measurable η hd hl₀ α
  change _ = p y + ∫⁻ sz, F sz y ∂μ.prod volume
  unfold F
  unfold moments_relativeCell moments_periodizeENN
  simp_rw [moments_relative_kernel_duhamel η hd hv hl₀ hdl α ht x]
  rw [ENNReal.tsum_add]
  have hfree : (∑' β : lattice l,
      ENNReal.ofReal (heatKernel (2 * t) (y + β - x - t • α))) = p y := by
    exact tsum_congr fun β => congrArg (fun z => ENNReal.ofReal (heatKernel (2 * t) z)) (by abel)
  rw [hfree]
  congr 1
  have hD (β : lattice l) : Measurable (fun sz : ℝ × Plane =>
      w sz.1 sz.2 * relativeKernel η d v l α (t - sz.1) sz.2 (y + β)) := by
    have harg : Measurable (fun sz : ℝ × Plane => (t - sz.1, (sz.2, y + (β : Plane)))) :=
      (measurable_fst.const_sub t).prodMk (measurable_snd.prodMk measurable_const)
    change Measurable ((fun sz : ℝ × Plane => w sz.1 sz.2) *
      (k ∘ fun sz : ℝ × Plane => (t - sz.1, (sz.2, y + (β : Plane)))))
    exact hm.mul (hKm.comp harg)

  have hh (β : lattice l) : (∫⁻ s in Ioo 0 t, ∫⁻ z, w s z *
      relativeKernel η d v l α (t - s) z (y + β)) =
      ∫⁻ sz, w sz.1 sz.2 * relativeKernel η d v l α (t - sz.1) sz.2 (y + β)
        ∂μ.prod volume :=
    (lintegral_prod _ (hD β).aemeasurable).symm
  change (∑' β : lattice l, ∫⁻ s in Ioo 0 t, ∫⁻ z, w s z *
    relativeKernel η d v l α (t - s) z (y + β)) = _
  simp_rw [hh]
  rw [← lintegral_tsum (fun β => (hD β).aemeasurable)]
  apply lintegral_congr
  intro sz
  change (∑' β : lattice l, w sz.1 sz.2 *
    relativeKernel η d v l α (t - sz.1) sz.2 (y + β)) = _
  rw [ENNReal.tsum_mul_left]

public theorem moments_relativeRow_duhamel (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 4 ≤ l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {T t : ℝ} (ht : 0 < t) (htT : t ≤ T) (ht₄ : t ≤ 4) (x : Plane) :
    moments_relativeRow η d v l α T t x ≤ ENNReal.ofReal (5 * Real.sqrt T / Real.sqrt t) +
      ∫⁻ s in Ioo 0 t, ∫⁻ z,
        ENNReal.ofReal (heatKernel (2 * s) (z - x - s • α)) *
          ENNReal.ofReal (periodize l (pairPotential η d v) z) *
          moments_relativeRow η d v l α T (t - s) z := by
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 4).trans_le hl
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let ν : Measure Plane := volume.restrict (cell l)
  let p (y : Plane) := moments_cellHeat l (2 * t) (y - (x + t • α))
  let w := moments_rowInteraction η d v l α x
  let F (sz : ℝ × Plane) (y : Plane) :=
    w sz.1 sz.2 * moments_relativeCell η d v l α (t - sz.1) sz.2 y
  have hpm : Measurable p := by
    have hm : Measurable (fun y : Plane => ENNReal.ofReal (heatKernel (2 * t) y)) :=
      (resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    exact (moments_periodizeENN_measurable l hm).comp (measurable_id.sub_const _)
  have hm : Measurable (fun sz : ℝ × Plane => w sz.1 sz.2) :=
    moments_rowInteraction_measurable η hd hl₀ α x
  let k (q : ℝ × (Plane × Plane)) := moments_relativeCell η d v l α q.1 q.2.1 q.2.2
  have hKm' : Measurable k := moments_relativeCell_measurable η hd hl₀ α
  have harg : Measurable (fun p : (ℝ × Plane) × Plane => (t - p.1.1, (p.1.2, p.2))) :=
    (measurable_fst.fst.const_sub t).prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hF : Measurable (fun q : (ℝ × Plane) × Plane => F q.1 q.2) := by
    change Measurable ((fun q : (ℝ × Plane) × Plane => w q.1.1 q.1.2) *
      (k ∘ fun q : (ℝ × Plane) × Plane => (t - q.1.1, (q.1.2, q.2))))
    exact (hm.comp measurable_fst).mul (hKm'.comp harg)

  have he (y : Plane) : moments_relativeCell η d v l α t x y =
      p y + ∫⁻ sz, F sz y ∂μ.prod volume :=
    moments_relativeCell_duhamel η hd hv hl₀ hdl α ht x y
  have hN (sz : ℝ × Plane) :
      moments_rowNorm ν (ENNReal.ofReal (Real.sqrt T)) (F sz) = w sz.1 sz.2 * moments_relativeRow η d v l α T (t - sz.1) sz.2 := by
    have hkarg : Measurable (fun y : Plane => (t - sz.1, (sz.2, y))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hk : Measurable (moments_relativeCell η d v l α (t - sz.1) sz.2) := by
      change Measurable (k ∘ fun y : Plane => (t - sz.1, (sz.2, y)))
      exact hKm'.comp hkarg
    exact moments_rowNorm_smul _ _ _ hk
  change moments_rowNorm ν (ENNReal.ofReal (Real.sqrt T)) (moments_relativeCell η d v l α t x) ≤ _
  rw [funext he]
  refine (moments_rowNorm_add_le _ _ hpm (hF.lintegral_prod_left')).trans ?_
  have h := (moments_rowNorm_integral_le (μ.prod volume) ν (ENNReal.ofReal (Real.sqrt T)) hF)
  simp_rw [hN] at h
  let R (p : ℝ × Plane) := moments_relativeRow η d v l α T p.1 p.2
  have hRm : Measurable R := moments_relativeRow_measurable η hd hl₀ α T
  have hargR : Measurable (fun p : ℝ × Plane => (t - p.1, p.2)) :=
    (measurable_fst.const_sub t).prodMk measurable_snd
  have hme : Measurable (fun p : ℝ × Plane => w p.1 p.2 * R (t - p.1, p.2)) :=
    hm.mul (hRm.comp hargR)

  rw [lintegral_prod _ hme.aemeasurable] at h
  exact add_le_add (moments_free_rowNorm_bound hl ht ht₄ htT _) h

end KPZ
