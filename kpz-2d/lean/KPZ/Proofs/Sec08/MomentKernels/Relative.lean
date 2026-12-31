module

public import KPZ.Defs.Sec08
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Foundations.FeynmanKac
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The relative kernel of Lemma 8.4

The one-particle Feynman–Kac equation, with time doubled and potential and drift
halved, yields the planar equation underlying Step 4 of the proof of Lemma 8.4.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

private theorem moments_relative_drift (s : ℝ) (α : Plane) :
    (2 * s) • ((1 / 2 : ℝ) • α) = s • α := by
  rw [smul_smul]
  congr 1
  ring

private theorem moments_relative_input_integral (F : Plane → ℝ≥0∞) :
    (∫⁻ z : Fin 1 → Plane, F (z 0)) = ∫⁻ z, F z :=
  (volume_preserving_funUnique (Fin 1) Plane).lintegral_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) Plane).measurableEmbedding F

public theorem moments_lintegral_Ioo_double (F : ℝ → ℝ≥0∞) (t : ℝ) :
    (∫⁻ s in Set.Ioo 0 t, F (2 * s)) =
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ u in Set.Ioo 0 (2 * t), F u := by
  let e := (Homeomorph.smul (isUnit_iff_ne_zero.2 (by norm_num : (2 : ℝ) ≠ 0)).unit :
    ℝ ≃ₜ ℝ).toMeasurableEquiv
  have he (s : ℝ) : e s = 2 * s := rfl
  have hm : Measure.map e (volume : Measure ℝ) = (2 : ℝ≥0∞)⁻¹ • volume := by
    change Measure.map (fun x : ℝ => (2 : ℝ) • x) volume = _
    rw [Measure.map_addHaar_smul volume (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Module.finrank_self, pow_one, abs_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hpre : e ⁻¹' Set.Ioo 0 (2 * t) = Set.Ioo 0 t := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioo, he]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hmap : Measure.map e (volume.restrict (Set.Ioo 0 t)) =
      (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioo 0 (2 * t)) := by
    rw [← hpre, ← e.measurableEmbedding.restrict_map, hm, Measure.restrict_smul]
  change _ = (2 : ℝ≥0∞)⁻¹ • (∫⁻ u in Set.Ioo 0 (2 * t), F u)
  rw [← lintegral_smul_measure, ← hmap, e.measurableEmbedding.lintegral_map]
  rfl

public theorem moments_relative_kernel_le (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {t : ℝ} (ht : 0 < t) (x y : Plane) :
    relativeKernel η d v l α t x y ≤
      ENNReal.ofReal (Real.exp (v * rescale d η.autocorr 0 * t)) *
        ENNReal.ofReal (heatKernel (2 * t) (y - x - t • α)) := by
  let V (p : Fin 1 → Plane) := periodize l (pairPotential η d v) (p 0) / 2
  have hm : Measurable V := ((moments_continuous_periodized_pairPotential η hd hl).comp
    (continuous_apply 0)).measurable.div_const _
  have hb (p : Fin 1 → Plane) : |V p| ≤ v * rescale d η.autocorr 0 / 2 := by
    have hp := moments_periodized_pairPotential_bounds η hd hv hl hdl (p 0)
    rw [abs_of_nonneg (div_nonneg hp.1 (by norm_num))]
    exact div_le_div_of_nonneg_right hp.2 (by norm_num)
  have he : v * rescale d η.autocorr 0 / 2 * (2 * t) =
      v * rescale d η.autocorr 0 * t := by ring
  simpa only [relativeKernel, V, Fin.prod_univ_one, he, moments_relative_drift] using
    (Foundations.feynmanKacKernelLaws 1 V hm _ hb (fun _ => (1 / 2 : ℝ) • α)
      (2 * t) (2 * t) (by positivity) (by positivity) (fun _ => x) (fun _ => y)).1

public theorem moments_relative_kernel_duhamel (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {t : ℝ} (ht : 0 < t) (x y : Plane) :
    relativeKernel η d v l α t x y =
      ENNReal.ofReal (heatKernel (2 * t) (y - x - t • α)) +
        ∫⁻ s in Set.Ioo 0 t, ∫⁻ z,
          ENNReal.ofReal (heatKernel (2 * s) (z - x - s • α)) *
          ENNReal.ofReal (periodize l (pairPotential η d v) z) *
          relativeKernel η d v l α (t - s) z y := by
  let V (p : Fin 1 → Plane) := periodize l (pairPotential η d v) (p 0) / 2
  have hm : Measurable V := ((moments_continuous_periodized_pairPotential η hd hl).comp
    (continuous_apply 0)).measurable.div_const _
  have hb (p : Fin 1 → Plane) := moments_periodized_pairPotential_bounds η hd hv hl hdl (p 0)
  rw [relativeKernel, Foundations.feynmanKacDuhamel 1 V hm
    (fun p => div_nonneg (hb p).1 (by norm_num))
    ⟨v * rescale d η.autocorr 0 / 2, fun p => div_le_div_of_nonneg_right (hb p).2 (by norm_num)⟩
    _ _ (by positivity)]
  simp only [Fin.prod_univ_one, moments_relative_drift]
  congr 1
  let F (u : ℝ) : ℝ≥0∞ := ∫⁻ z : Fin 1 → Plane,
    ENNReal.ofReal (heatKernel u (z 0 - x - u • (1 / 2 : ℝ) • α)) *
    ENNReal.ofReal (V z) * feynmanKacKernel V (fun _ => (1 / 2 : ℝ) • α)
      (2 * t - u) z (fun _ => y)
  let G (s : ℝ) : ℝ≥0∞ := ∫⁻ z : Plane,
    ENNReal.ofReal (heatKernel (2 * s) (z - x - s • α)) *
    ENNReal.ofReal (periodize l (pairPotential η d v) z) *
    relativeKernel η d v l α (t - s) z y
  change (∫⁻ u in Set.Ioo 0 (2 * t), F u) = ∫⁻ s in Set.Ioo 0 t, G s
  have hFG (s : ℝ) : F (2 * s) = (2 : ℝ≥0∞)⁻¹ * G s := by
    have hz (z : Fin 1 → Plane) : (fun _ : Fin 1 => z 0) = z := by
      funext i
      rw [Subsingleton.elim i 0]
    have htime : 2 * t - 2 * s = 2 * (t - s) := by ring
    simp only [F, moments_relative_drift, htime]
    rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ⊤), ← moments_relative_input_integral]
    apply lintegral_congr
    intro z
    have hhalf : ENNReal.ofReal (V z) =
        ENNReal.ofReal (periodize l (pairPotential η d v) (z 0)) * (2 : ℝ≥0∞)⁻¹ := by
      change ENNReal.ofReal (periodize l (pairPotential η d v) (z 0) / 2) = _
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (hb z).1, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    simp only [relativeKernel, hz]
    rw [hhalf]
    ac_rfl
  have h := moments_lintegral_Ioo_double F t
  simp_rw [hFG] at h
  rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)] at h
  exact (ENNReal.mul_right_inj (a := (2 : ℝ≥0∞)⁻¹) (by norm_num) (by norm_num)).mp h.symm

public theorem moments_relativeKernel_measurable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (α : Plane) :
    Measurable (fun p : ℝ × (Plane × Plane) => relativeKernel η d v l α p.1 p.2.1 p.2.2) := by
  let V (p : Fin 1 → Plane) := periodize l (pairPotential η d v) (p 0) / 2
  have hm : Measurable V := ((moments_continuous_periodized_pairPotential η hd hl).comp
    (continuous_apply 0)).measurable.div_const _
  let E := (ℝ × (Fin 1 → Plane)) × ((Fin 1 → Plane) × (Fin 1 → Plane))
  let T (p : ℝ × (Plane × Plane)) : E :=
    ((2 * p.1, fun _ => (1 / 2 : ℝ) • α), ((fun _ => p.2.1), (fun _ => p.2.2)))
  let K (p : E) := feynmanKacKernel V p.1.2 p.1.1 p.2.1 p.2.2
  have hk : Measurable K := Foundations.feynmanKacMeasurability 1 V hm
  have hx : Measurable (fun p : ℝ × (Plane × Plane) => fun _ : Fin 1 => p.2.1) :=
    Measurable.of_eval (fun _ => measurable_snd.fst)
  have hy : Measurable (fun p : ℝ × (Plane × Plane) => fun _ : Fin 1 => p.2.2) :=
    Measurable.of_eval (fun _ => measurable_snd.snd)
  have ht : Measurable (fun p : ℝ × (Plane × Plane) => 2 * p.1) := measurable_fst.const_mul _
  have hp : Measurable T := (ht.prodMk measurable_const).prodMk (hx.prodMk hy)
  have he : (fun p : ℝ × (Plane × Plane) => relativeKernel η d v l α p.1 p.2.1 p.2.2) =
      K ∘ T := by
    funext p
    rfl
  rw [he]
  exact hk.comp hp

end KPZ
