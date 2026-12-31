module

public import KPZ.Defs.Sec08
import KPZ.Proofs.Sec08.MomentKernels.Relative
import KPZ.Proofs.Sec08.MomentKernels.Potential

/-!
# Ordered-time terms of the relative kernel

Steps 2 and 3 of the proof of Lemma 9.10. Repeated Duhamel expansion
of the positive relative kernel retains every finite sum of its ordered-time terms.
The drift is zero after translating by the proposed test line.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

/-- The order-`j` term of the relative kernel, with a potential insertion at each visit. -/
@[expose] public noncomputable def relativeSeriesTerm (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) :
    ℕ → ℝ → Plane → Plane → ℝ≥0∞
  | 0, t, x, y => ENNReal.ofReal (heatKernel (2 * t) (y - x))
  | j + 1, t, x, y =>
      ∫⁻ s in Ioo 0 t, ∫⁻ z,
        ENNReal.ofReal (heatKernel (2 * s) (z - x)) *
        ENNReal.ofReal (periodize l (pairPotential η d v) z) *
        relativeSeriesTerm η d v l j (t - s) z y

/-- Joint measurability permits summing a finite number of ordered-time terms under the Duhamel
integrals. -/
public theorem relativeSeriesTerm_measurable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (j : ℕ) :
    Measurable (fun p : ℝ × (Plane × Plane) => relativeSeriesTerm η d v l j p.1 p.2.1 p.2.2) := by
  induction j with
  | zero =>
    simp only [relativeSeriesTerm]
    unfold heatKernel
    fun_prop
  | succ j ih =>
    let W := fun z => ENNReal.ofReal (periodize l (pairPotential η d v) z)
    have hW : Measurable W :=
      (moments_continuous_periodized_pairPotential η hd hl).measurable.ennreal_ofReal
    let B := ℝ × (Plane × Plane)
    let L : (B × ℝ) × Plane → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (heatKernel (2 * p.1.2) (p.2 - p.1.1.2.1)) * W p.2 *
        relativeSeriesTerm η d v l j (p.1.1.1 - p.1.2) p.2 p.1.1.2.2
    have hP : Measurable (fun p : (B × ℝ) × Plane =>
        ENNReal.ofReal (heatKernel (2 * p.1.2) (p.2 - p.1.1.2.1))) := by
      unfold heatKernel
      dsimp [B]
      fun_prop
    have hq : Measurable (fun p : (B × ℝ) × Plane =>
        (p.1.1.1 - p.1.2, p.2, p.1.1.2.2)) :=
      (measurable_fst.fst.fst.sub measurable_fst.snd).prodMk
        (measurable_snd.prodMk measurable_fst.fst.snd.snd)
    have hL : Measurable L := (hP.mul (hW.comp measurable_snd)).mul (ih.comp hq)
    let A : Set (B × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1.1}
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst.fst)
    have hI : Measurable (A.indicator (fun p => ∫⁻ z : Plane, L (p, z))) :=
      hL.lintegral_prod_right'.indicator hA
    have he (p : B) : relativeSeriesTerm η d v l (j + 1) p.1 p.2.1 p.2.2 =
        ∫⁻ s : ℝ, (A.indicator (fun p => ∫⁻ z : Plane, L (p, z))) (p, s) := by
      rw [relativeSeriesTerm, ← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro s
      by_cases hs : s ∈ Ioo (0 : ℝ) p.1
      · rw [indicator_of_mem hs, indicator_of_mem (show (p, s) ∈ A from hs)]
      · rw [indicator_of_notMem hs, indicator_of_notMem (show (p, s) ∉ A from hs)]
    exact (funext he).symm ▸ hI.lintegral_prod_right'

/-- The relative kernel dominates its finite Duhamel expansion through order `N`. -/
public theorem relativeSeriesTerm_sum_le (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l)
    (N : ℕ) {t : ℝ} (ht : 0 < t) (x y : Plane) :
    ∑ j ∈ Finset.range (N + 1), relativeSeriesTerm η d v l j t x y ≤
      relativeKernel η d v l 0 t x y := by
  induction N generalizing t x with
  | zero =>
    rw [Finset.sum_range_one, relativeSeriesTerm,
      moments_relative_kernel_duhamel η hd hv hl hdl _ ht x y, smul_zero, sub_zero]
    exact le_self_add
  | succ N ih =>
    rw [Finset.sum_range_succ', relativeSeriesTerm, moments_relative_kernel_duhamel η hd hv hl hdl _ ht x y]
    simp only [smul_zero, sub_zero]
    rw [add_comm]
    apply add_le_add_right
    let W := fun z => ENNReal.ofReal (periodize l (pairPotential η d v) z)
    let Q := fun s z => ENNReal.ofReal (heatKernel (2 * s) (z - x)) * W z
    let L := fun j (p : ℝ × Plane) => Q p.1 p.2 * relativeSeriesTerm η d v l j (t - p.1) p.2 y
    have hW : Measurable W :=
      (moments_continuous_periodized_pairPotential η hd hl).measurable.ennreal_ofReal
    have hQ : Measurable (fun p : ℝ × Plane => Q p.1 p.2) := by
      have hs : Measurable (fun p : ℝ × Plane => ENNReal.ofReal (heatKernel (2 * p.1) (p.2 - x))) := by
        unfold heatKernel
        fun_prop
      exact hs.mul (hW.comp measurable_snd)
    have hL (j : ℕ) : Measurable (L j) :=
      hQ.mul ((relativeSeriesTerm_measurable η hd hl j).comp
        ((measurable_const.sub measurable_fst).prodMk (measurable_snd.prodMk measurable_const)))
    have he (j : ℕ) : relativeSeriesTerm η d v l (j + 1) t x y = ∫⁻ s in Ioo 0 t, ∫⁻ z, L j (s, z) := rfl
    simp only [he]
    rw [← lintegral_finsetSum _ (fun j _ => (hL j).lintegral_prod_right')]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) t))]
      with s hs
    have hLs (j : ℕ) : Measurable (fun z => L j (s, z)) := (hL j).comp measurable_prodMk_left
    rw [← lintegral_finsetSum _ (fun j _ => hLs j)]
    apply lintegral_mono
    intro z
    simp only [L, ← Finset.mul_sum]
    exact mul_le_mul_right (ih (sub_pos.mpr hs.2) z) _

end KPZ.LocalTest
