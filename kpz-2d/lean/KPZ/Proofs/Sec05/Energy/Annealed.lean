module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Sec05.Energy
import KPZ.Proofs.Sec05.Energy.Convexity
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec05.Energy.Translation
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.MeasureTheory.Group.Integral
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Averaging the heat-semigroup mixture

Translation invariance and integration of the reciprocal Gaussian bound
remove the random mixing weight in Step 1 of the proof of Proposition 5.10.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ.Energy

open Foundations.HeightHeat

private noncomputable def gaussian (s : ℝ) (x z : Plane) :=
  heatKernel (s * (s - 1)) (x - (s - 1) • z)

private theorem measurable_gaussian (s : ℝ) :
    Measurable (fun p : Plane × Plane => gaussian s p.1 p.2) := by
  unfold gaussian heatKernel
  fun_prop

private theorem measurable_lift_density (s : ℝ) :
    Measurable (fun p : (Plane × Height) × Plane =>
      ENNReal.ofReal (heatKernel s (p.1.1 - p.2) *
        Real.exp (p.1.2 p.2 - smoothedHeight s p.1.2 p.1.1))) := by
  have H := Foundations.maximiserMeasurable.1
  let f (p : (Plane × Height) × Plane) : (ℝ × Height) × Plane := ((s, p.1.2), p.1.1)
  have hf : Measurable f := (measurable_const.prodMk
    (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_fst)
  have hsm : Measurable (fun p : (Plane × Height) × Plane =>
      smoothedHeight s p.1.2 p.1.1) := H.comp hf
  unfold heatKernel
  fun_prop (disch := assumption)

private theorem measurable_gaussian_integral_aux (s : ℝ)
    {m : Plane × Height → Plane} {f : (Plane × Height) × Plane → Plane}
    (hm : Measurable m) (hf : Measurable f) :
    Measurable (fun p : Plane × Height =>
      ∫⁻ y, ENNReal.ofReal (gaussian s p.1 (f (p, y))) ∂maximiser 1 p.2 (m p)) := by
  let G (p : (Plane × Height) × Plane) : Plane × Plane := (p.1.1, f p)
  have hG : Measurable G := (measurable_fst.comp measurable_fst).prodMk hf
  let F (p : (Plane × Height) × Plane) := ((m p.1, p.1.2), p.2)
  have hF : Measurable F :=
    ((hm.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hw := (measurable_lift_density 1).comp hF
  have hg := (measurable_gaussian s).ennreal_ofReal.comp hG
  have H := (hw.mul hg).lintegral_prod_right' (ν := (volume : Measure Plane))
  have he (p : Plane × Height) :
      (∫⁻ y, ENNReal.ofReal (gaussian s p.1 (f (p, y))) ∂maximiser 1 p.2 (m p)) =
        ∫⁻ y, ENNReal.ofReal (heatKernel 1 (m p - y) *
          Real.exp (p.2 y - smoothedHeight 1 p.2 (m p))) * ENNReal.ofReal (gaussian s p.1 (f (p, y))) := by
    have H := (measurable_lift_density 1).comp
      (show Measurable (fun y : Plane => ((m p, p.2), y)) from measurable_const.prodMk measurable_id)
    have hD : Measurable (fun y : Plane => ENNReal.ofReal (heatKernel 1 (m p - y) *
          Real.exp (p.2 y - smoothedHeight 1 p.2 (m p)))) := by
      simpa only [Function.comp_def] using H
    have H' := hg.comp (show Measurable (fun y : Plane => (p, y)) from
      measurable_const.prodMk measurable_id)
    have hG' : Measurable (fun y : Plane => ENNReal.ofReal (gaussian s p.1 (f (p, y)))) := by
      simpa only [Function.comp_def, G] using H'
    simpa only [maximiser, Pi.mul_apply] using
      lintegral_withDensity_eq_lintegral_mul volume hD hG'
  simp_rw [he]
  simpa only [Function.comp_def, F, G, Pi.mul_apply] using H

private theorem measurable_gaussian_integral (s : ℝ) (shift : Bool) :
    Measurable (fun p : Plane × Height =>
      ∫⁻ y, ENNReal.ofReal (gaussian s p.1 (if shift then y - p.1 else y))
        ∂maximiser 1 p.2 (if shift then p.1 else 0)) := by
  cases shift
  · exact measurable_gaussian_integral_aux s (m := fun _ => 0) (f := Prod.snd)
      measurable_const measurable_snd
  · exact measurable_gaussian_integral_aux s (m := Prod.fst) (f := fun p => p.2 - p.1.1)
      measurable_fst (measurable_snd.sub (measurable_fst.comp measurable_fst))

private theorem integral_gaussian_eq_lintegral {s : ℝ} (hs : 1 < s)
    (x : Plane) (shift : Bool) (A : Measure Plane) [IsProbabilityMeasure A] :
    ENNReal.ofReal (∫ y, gaussian s x (if shift then y - x else y) ∂A) =
      ∫⁻ y, ENNReal.ofReal (gaussian s x (if shift then y - x else y)) ∂A := by
  have hτ : 0 < s * (s - 1) := mul_pos (zero_lt_one.trans hs) (sub_pos.mpr hs)
  let f (y : Plane) := gaussian s x (if shift then y - x else y)
  have hf : Measurable f := by
    cases shift <;> simp only [f, Bool.false_eq_true, ite_false, ite_true, gaussian, heatKernel] <;> fun_prop
  have hn (y : Plane) : 0 ≤ f y := (kernel_pos hτ _).le
  have hI : Integrable f A := by
    refine Integrable.of_bound hf.aestronglyMeasurable (2 * Real.pi * (s * (s - 1)))⁻¹
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn y)]
    unfold f gaussian heatKernel
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  exact ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hn)

private theorem measurable_excess (η : Mollifier) {r : ℝ} (hr : 0 < r)
    {l : ℝ≥0∞} (hl : 0 < l) (s γ K : ℝ) :
    Measurable (fun p : Plane × Height =>
      ENNReal.ofReal (max (pairDensity η l r (maximiser s p.2 p.1) / γ - K) 0)) :=
  ((((measurable_pairDensity_centre η hr hl s).div_const γ).sub_const K).max
    measurable_const).ennreal_ofReal

public theorem averaged_excess_mixture (hI : Foundations.StationaryInvariance.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {r : ℝ} (hr : 0 < r) (hrl : ENNReal.ofReal r ≤ l)
    {s : ℝ} (hs : 1 < s) {γ : ℝ} (hγ : 0 < γ) (K : ℝ) :
    (∫⁻ h, ENNReal.ofReal (max (pairDensity η l r (maximiser s h 0) / γ - K) 0) ∂μ) ≤
      ENNReal.ofReal (s ^ 2) *
        ∫⁻ h, ENNReal.ofReal (max (pairDensity η l r (maximiser 1 h 0) / γ - K) 0) ∂μ := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let φ (x : Plane) (h : Height) :=
    ENNReal.ofReal (max (pairDensity η l r (maximiser 1 h x) / γ - K) 0)
  let W (x : Plane) (h : Height) :=
    ∫⁻ y, ENNReal.ofReal (gaussian s x (y - x)) ∂maximiser 1 h x
  let V (x : Plane) (h : Height) :=
    ∫⁻ y, ENNReal.ofReal (gaussian s x y) ∂maximiser 1 h 0
  have hφ : Measurable (fun p : Plane × Height => φ p.1 p.2) := measurable_excess η hr hl 1 γ K
  have hφ₀ : Measurable (φ 0) := by
    have H := hφ.comp (show Measurable (fun h : Height => ((0 : Plane), h)) from
      measurable_const.prodMk measurable_id)
    simpa only [Function.comp_def] using H
  have hW : Measurable (fun p : Plane × Height => W p.1 p.2) := measurable_gaussian_integral s true
  have hV : Measurable (fun p : Plane × Height => V p.1 p.2) := measurable_gaussian_integral s false
  have hVx (x : Plane) : Measurable (V x) := by
    have H := hV.comp (show Measurable (fun h : Height => (x, h)) from
      measurable_const.prodMk measurable_id)
    simpa only [Function.comp_def] using H
  have hφW : Measurable (fun p : Plane × Height => φ p.1 p.2 * W p.1 p.2) := hφ.mul hW
  have hφV : Measurable (fun p : Plane × Height => φ 0 p.2 * V p.1 p.2) :=
    (hφ₀.comp measurable_snd).mul hV
  have hshift (x : Plane) :
      (∫⁻ h, φ x h * W x h ∂μ) = ∫⁻ h, φ 0 h * V x h ∂μ := by
    calc
      _ = ∫⁻ h, φ 0 (translateHeight x h) * V x (translateHeight x h) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hμ.2.1] with h hh
        have hper : IsPeriodic l (translateHeight x h) := by
          intro a ha y
          simp only [translateHeight_apply, ← add_assoc]
          exact hh.1 a ha _
        let _ := probability_maximiser hl hlt one_pos hh.1 x
        let _ := probability_maximiser hl hlt one_pos hper (0 : Plane)
        have hW' : W x h = V x (translateHeight x h) := by
          have h₁ : ENNReal.ofReal (∫ y, gaussian s x (y - x) ∂maximiser 1 h x) = W x h :=
            integral_gaussian_eq_lintegral hs x true (maximiser 1 h x)
          have h₂ : ENNReal.ofReal (∫ y, gaussian s x y ∂maximiser 1 (translateHeight x h) 0) =
              V x (translateHeight x h) :=
            integral_gaussian_eq_lintegral hs x false (maximiser 1 (translateHeight x h) 0)
          rw [← h₁, ← h₂, integral_shifted_maximiser hl hlt one_pos hh.1 x (gaussian s x)]
        rw [hW', show φ x h = φ 0 (translateHeight x h) by
          unfold φ
          rw [pairDensity_shift hl hlt one_pos hh.1 x]]
      _ = _ := by
        rw [← lintegral_map (f := fun h => φ 0 h * V x h)
          (hφ₀.mul (hVx x)) (measurable_translateHeight x), map_translateHeight hI hd hv hdl hlt hμ x]
  have hmass (h : Height) (hh : IsPeriodic l h) : (∫⁻ x, V x h) = 1 := by
    let A := maximiser 1 h 0
    let _ : IsProbabilityMeasure A := probability_maximiser hl hlt one_pos hh _
    have ht : 0 < s * (s - 1) := mul_pos (zero_lt_one.trans hs) (sub_pos.mpr hs)
    have hmass' (y : Plane) : (∫⁻ x, ENNReal.ofReal (gaussian s x y)) = 1 := by
      have he (x : Plane) : gaussian s x y = heatKernel (s * (s - 1)) ((s - 1) • y - x) := by
        simp only [gaussian, heatKernel, norm_sub_rev]
      simp_rw [he]
      rw [← ofReal_integral_eq_lintegral_ofReal (kernel_integrable ht _)
        (ae_of_all _ fun x => (kernel_pos ht _).le), kernel_mass ht, ENNReal.ofReal_one]
    rw [show (∫⁻ x, V x h) = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (gaussian s x y) ∂A from rfl,
      lintegral_lintegral_swap (measurable_gaussian s).ennreal_ofReal.aemeasurable]
    simp only [hmass', lintegral_const, measure_univ, mul_one]
  calc
    _ ≤ ENNReal.ofReal (s ^ 2) * (∫⁻ h, (∫⁻ x, φ x h * W x h) ∂μ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [hμ.2.1] with h hh
      obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh.1
      have hC' (x : Plane) := (le_abs_self (h x)).trans (hC x)
      let ψ (x : Plane) := max (pairDensity η l r (maximiser 1 h x) / γ - K) 0
      have hψ (x : Plane) : 0 ≤ ψ x := le_max_right _ _
      have hψm : Measurable ψ := by
        have H := (measurable_pairDensity_centre η hr hl 1).comp
          (show Measurable (fun x : Plane => (x, h)) from measurable_id.prodMk measurable_const)
        exact (((H.div_const γ).sub_const K).max measurable_const)
      let J := centreDensity s h
      have hJ : Integrable J := centreDensity_integrable hs hC'
      have hJ₀ := centreDensity_nonneg hs hC'
      let Q := max (rescale r η.autocorr 0 / γ - K) 0
      have hψb (x : Plane) : ψ x ≤ Q := by
        let _ := probability_maximiser hl hlt one_pos hh.1 x
        exact max_le_max (sub_le_sub_right (div_le_div_of_nonneg_right
          (by simpa only [rescale, smul_zero, inv_pow] using
            pairDensity_le η hr hl hrl (maximiser 1 h x)) hγ.le) K) le_rfl
      have hprod : Integrable (fun x => J x * ψ x) :=
        (hJ.mul_const Q).mono' (hJ.aemeasurable.mul hψm.aemeasurable).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hJ₀ x) (hψ x))]
            exact mul_le_mul_of_nonneg_left (hψb x) (hJ₀ x))
      refine (ENNReal.ofReal_le_ofReal (excess_mixture η hr hl hlt hrl hs hh.1 hγ K)).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal hprod
        (ae_of_all _ fun x => mul_nonneg (hJ₀ x) (hψ x)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      let _ := probability_maximiser hl hlt one_pos hh.1 x
      have hJx := ENNReal.ofReal_le_ofReal (centreDensity_le hs hC' x)
      have hW' : ENNReal.ofReal (∫ y, heatKernel (s * (s - 1)) (x - (s - 1) • (y - x))
          ∂maximiser 1 h x) = W x h := integral_gaussian_eq_lintegral hs x true (maximiser 1 h x)
      rw [ENNReal.ofReal_mul (sq_nonneg s), hW'] at hJx
      change ENNReal.ofReal (J x * ψ x) ≤ ENNReal.ofReal (s ^ 2) * (φ x h * W x h)
      rw [ENNReal.ofReal_mul (hJ₀ x), show ENNReal.ofReal (ψ x) = φ x h from rfl]
      exact (mul_le_mul_of_nonneg_right hJx bot_le).trans_eq (by
        rw [mul_assoc, mul_comm (W x h)])
    _ = ENNReal.ofReal (s ^ 2) * ∫⁻ x, ∫⁻ h, φ x h * W x h ∂μ := by
      have H := hφW.comp
        (show Measurable (Prod.swap : Height × Plane → Plane × Height) from measurable_swap)
      have hm : Measurable (fun p : Height × Plane => φ p.2 p.1 * W p.2 p.1) := by
        simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using H
      rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = ENNReal.ofReal (s ^ 2) * ∫⁻ x, ∫⁻ h, φ 0 h * V x h ∂μ := by
      simp_rw [hshift]
    _ = _ := by
      rw [lintegral_lintegral_swap hφV.aemeasurable]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [hμ.2.1] with h hh
      have hVh : Measurable (fun x => V x h) := by
        have H := hV.comp (show Measurable (fun x : Plane => (x, h)) from
          measurable_id.prodMk measurable_const)
        simpa only [Function.comp_def] using H
      rw [lintegral_const_mul _ hVh, hmass h hh.1, mul_one]

end KPZ.Energy
