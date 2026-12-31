module

public import KPZ.Proofs.Foundations.Flow.Killing.Kernel
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity
import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Measurability and bounds for transfer integrals

The free density in (5.1) is a probability density, and the
attracted density is dominated by it times the exponential of the
potential bound (Section 5.1; the proof of Lemma 5.8).
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.Killing

variable {l : ℝ≥0∞} {n : ℕ}

public theorem free_density_eq (r t : ℝ) (Z X : Fin n → Plane) :
    (∏ i, transferDensity l r t (Z i) (X i)) =
      torusHeat l (t - r) (X - Z) * (torusHeat l r X / torusHeat l t Z) := by
  simp only [transferDensity, torusHeat, Pi.sub_apply, Finset.prod_div_distrib,
    Finset.prod_mul_distrib]
  ring

public theorem free_density_integrable (hl : 0 < l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) (Z : Fin n → Plane) :
    IntegrableOn (fun X => ∏ i, transferDensity l r t (Z i) (X i)) (cellPi l n) ∧
      (∫ X in cellPi l n, ∏ i, transferDensity l r t (Z i) (X i)) = 1 := by
  let μ : Measure (Fin n → Plane) := volume.restrict (cellPi l n)
  let D (X : Fin n → Plane) := ∏ i, transferDensity l r t (Z i) (X i)
  have hm : Measurable D := by
    refine Finset.measurable_prod _ fun i _ => ?_
    let F (X : Fin n → Plane) := ((r,t),(Z i,X i))
    have hF : Measurable F :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_pi_apply i))
    exact (measurable_transferDensity l).comp hF
  have hD (X : Fin n → Plane) : 0 ≤ D X :=
    Finset.prod_nonneg fun i _ => transferDensity_nonneg hr hrt _ _
  have he : (∫⁻ X, ENNReal.ofReal (D X) ∂μ) = 1 := by
    dsimp only [μ, D]
    rw [volume_pi, cellPi, Measure.restrict_pi_pi]
    simp_rw [ENNReal.ofReal_prod_of_nonneg fun i _ => transferDensity_nonneg hr hrt (Z i) _]
    have hm' (i : Fin n) : Measurable (fun x : Plane =>
        ENNReal.ofReal (transferDensity l r t (Z i) x)) := by
      let F (x : Plane) := ((r,t),(Z i,x))
      have hF : Measurable F := measurable_const.prodMk (measurable_const.prodMk measurable_id)
      exact ((measurable_transferDensity l).comp hF).ennreal_ofReal
    rw [FeynmanKac.lintegral_fin_prod (fun i x => ENNReal.ofReal (transferDensity l r t (Z i) x)) hm']
    simp only [lintegral_transferDensity hl hlt hr hrt, Finset.prod_const_one]
  have hi : Integrable D μ := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hD), he]
    exact ENNReal.one_lt_top⟩
  exact ⟨hi, by rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hD)
    hm.aestronglyMeasurable, he, ENNReal.toReal_one]⟩

private theorem measurable_attracted_density (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hl : 0 < l) (s : ℝ) :
    Measurable (fun p : (ℝ × (Fin n → Plane)) × (Fin n → Plane) =>
      (attractedKernel η d v l (p.1.1 - s) p.1.2 p.2).toReal *
        (torusHeat l s p.2 / torusHeat l p.1.1 p.1.2)) := by
  let E := Fin n → Plane
  let k (q : ℝ × (E × E)) := attractedKernel η d v l q.1 q.2.1 q.2.2
  let F (p : (ℝ × E) × E) := (p.1.1 - s, p.1.2, p.2)
  have hk : Measurable k := measurable_attractedKernel (v := v) η hd hl n
  have hF : Measurable F :=
    (measurable_fst.fst.sub_const s).prodMk (measurable_fst.snd.prodMk measurable_snd)
  let H (p : ℝ × E) := torusHeat l p.1 p.2
  have hH : Measurable H := measurable_torusHeat l n
  have hHX : Measurable (fun p : (ℝ × E) × E => H (s, p.2)) :=
    hH.comp (measurable_const.prodMk measurable_snd)
  have hHZ : Measurable (fun p : (ℝ × E) × E => H p.1) := hH.comp measurable_fst
  change Measurable (fun p => (k (F p)).toReal * (H (s, p.2) / H p.1))
  have hK : Measurable (fun p => k (F p)) := hk.comp hF
  exact hK.ennreal_toReal.mul (hHX.div hHZ)

public theorem measurable_attracted_apply (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hl : 0 < l)
    (s : ℝ) {f : (Fin n → Plane) → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × (Fin n → Plane) => attractedTransfer η d v l s p.1 f p.2) := by
  let E := Fin n → Plane
  let N (p : (ℝ × E) × E) := (attractedKernel η d v l (p.1.1 - s) p.1.2 p.2).toReal *
    (torusHeat l s p.2 / torusHeat l p.1.1 p.1.2)
  let D (p : (ℝ × E) × E) := N p * f p.2
  have hN : Measurable N := measurable_attracted_density η hd hl s
  have hD : Measurable D := hN.mul (hf.comp measurable_snd)
  have hi : Measurable (fun p : ℝ × E => ∫ X, D (p, X) ∂volume.restrict (cellPi l n)) :=
    (hD.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (cellPi l n))).measurable
  have hc : Measurable (fun p : ℝ × E => f p.2) := hf.comp measurable_snd
  have hb : MeasurableSet {p : ℝ × E | s < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  change Measurable (fun p : ℝ × E =>
    if s < p.1 then (∫ X, D (p, X) ∂volume.restrict (cellPi l n)) else f p.2)
  exact hi.ite hb hc

public theorem attracted_density_bound (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hlt : l < ⊤) (hdl : ENNReal.ofReal d ≤ l) {r t : ℝ}
    (hr : 0 < r) (hrt : r < t) (Z X : Fin n → Plane) :
    let A := (attractedKernel η d v l (t - r) Z X).toReal *
      (torusHeat l r X / torusHeat l t Z)
    0 ≤ A ∧ A ≤ Real.exp (n * (n - 1) / 2 * pairPotential η d v 0 * (t - r)) *
      ∏ i, transferDensity l r t (Z i) (X i) := by
  dsimp only
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  have hR := torusHeat_pos hL hr X
  have hT := torusHeat_pos hL (hr.trans hrt) Z
  have h := attractedKernel_gaussian η hd hv hl hlt hdl (sub_pos.mpr hrt) Z X
  have hnon : 0 ≤ Real.exp (n * (n - 1) / 2 * pairPotential η d v 0 * (t - r)) *
      torusHeat l (t - r) (X - Z) := mul_nonneg (Real.exp_pos _).le (torusHeat_pos hL (sub_pos.mpr hrt) (X - Z)).le
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hnon] at hb
  refine ⟨mul_nonneg ENNReal.toReal_nonneg (div_nonneg hR.le hT.le), ?_⟩
  rw [free_density_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (div_nonneg hR.le hT.le)

public theorem attracted_integrable_bound (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hlt : l < ⊤) (hdl : ENNReal.ofReal d ≤ l) {r t : ℝ}
    (hr : 0 < r) (hrt : r < t) {f : (Fin n → Plane) → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ X, |f X| ≤ M) (Z : Fin n → Plane) :
    IntegrableOn (fun X => (attractedKernel η d v l (t-r) Z X).toReal *
      (torusHeat l r X / torusHeat l t Z) * f X) (cellPi l n) ∧
    |attractedTransfer η d v l r t f Z| ≤
      Real.exp (n * (n - 1) / 2 * pairPotential η d v 0 * (t - r)) * M := by
  let A (X : Fin n → Plane) := (attractedKernel η d v l (t-r) Z X).toReal *
    (torusHeat l r X / torusHeat l t Z)
  let C := Real.exp (n * (n - 1) / 2 * pairPotential η d v 0 * (t - r)) * M
  let D (X : Fin n → Plane) := ∏ i, transferDensity l r t (Z i) (X i)
  have hA : Measurable A := ((measurable_attractedKernel (v := v) η hd hl n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_toReal.mul
      (((measurable_torusHeat l n).comp (measurable_const.prodMk measurable_id)).div_const _)
  have hmaj (X : Fin n → Plane) : |A X * f X| ≤ C * D X := by
    have hb := attracted_density_bound η hd hv hl hlt hdl hr hrt Z X
    change 0 ≤ A X ∧ A X ≤ _ * D X at hb
    rw [abs_mul, abs_of_nonneg hb.1]
    exact (mul_le_mul hb.2 (hM X) (abs_nonneg _) (hb.1.trans hb.2)).trans_eq (by dsimp only [C]; ring)
  obtain ⟨hiD, hmass⟩ := free_density_integrable hl hlt hr hrt Z
  have hi : IntegrableOn (fun X => A X * f X) (cellPi l n) :=
    (hiD.const_mul C).mono' (hA.mul hf).aestronglyMeasurable
      (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hmaj X)
  refine ⟨hi, ?_⟩
  rw [attractedTransfer, ite_eq_left hrt]
  calc
    |∫ X in cellPi l n, A X * f X| ≤ ∫ X in cellPi l n, |A X * f X| :=
      by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (cellPi l n)) (fun X => A X * f X))
    _ ≤ ∫ X in cellPi l n, C * D X := integral_mono hi.abs (hiD.const_mul C) hmaj
    _ = _ := by rw [integral_const_mul, hmass, mul_one]

end KPZ.Foundations.Killing
