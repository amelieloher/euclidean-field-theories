module

public import KPZ.Statements.Sec05.Energy
public import KPZ.Proofs.Sec05.Energy.Heat
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Common.Moments
import KPZ.Proofs.Common.Cell

/-!
# Convexity of the pair density

The representation as a square of the mollified density is from
Section 5.3. It gives the excess estimate of Step 1 of the proof of Proposition 5.10 under
the heat-semigroup mixture.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Energy

open Foundations.HeightHeat

private noncomputable def profile (η : Mollifier) (r : ℝ) (l : ℝ≥0∞) (z y : Plane) :=
  periodize l (rescale r η) (y - z)

private theorem profile_continuous (η : Mollifier) {r : ℝ} (hr : 0 < r)
    {l : ℝ≥0∞} (hl : 0 < l) :
    Continuous (fun p : Plane × Plane => profile η r l p.1 p.2) :=
  (Foundations.Profile.contDiff_periodize hl (Foundations.Profile.contDiff_rescale η r)
    (fun _ => Foundations.Profile.rescale_vanishes η hr)).continuous.comp
      (continuous_snd.sub continuous_fst)

private theorem profile_bound (η : Mollifier) {r : ℝ} (hr : 0 < r)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    ∃ B, 0 ≤ B ∧ ∀ z y, |profile η r l z y| ≤ B := by
  let f : Height := ⟨periodize l (rescale r η),
    (Foundations.Profile.contDiff_periodize hl (Foundations.Profile.contDiff_rescale η r)
      (fun _ => Foundations.Profile.rescale_vanishes η hr)).continuous⟩
  have hp : IsPeriodic l f := fun a ha x => WeightAux.periodize_add_lattice l _ x ha
  obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := f) hp
  exact ⟨B, (abs_nonneg _).trans (hB 0), fun z y => hB (y - z)⟩

private theorem integrated_square {A c : Measure Plane} [IsProbabilityMeasure A]
    [IsFiniteMeasure c] {f : Plane → Plane → ℝ} {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z y, |f z y| ≤ B) (hf : Measurable (fun p : Plane × Plane => f p.1 p.2)) :
    (∫ y, ∫ w, ∫ z, f z y * f z w ∂c ∂A ∂A) =
      ∫ z, (∫ y, f z y ∂A) ^ 2 ∂c := by
  have hI : Measurable (fun z => ∫ y, f z y ∂A) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := A)).measurable
  have hb (z : Plane) : |∫ y, f z y ∂A| ≤ B := KPZ.abs_integral_le_const (hB z)
  have hm₁ (y : Plane) : Measurable (fun p : Plane × Plane => f p.2 y) := by
    have H := hf.comp (show Measurable (fun p : Plane × Plane => (p.2, y)) from
      measurable_snd.prodMk measurable_const)
    simpa only [Function.comp_def] using H
  have hm₂ : Measurable (fun p : Plane × Plane => f p.2 p.1) :=
    hf.comp measurable_swap
  have swap₁ (y : Plane) : Integrable (fun p : Plane × Plane => f p.2 y * f p.2 p.1)
      (A.prod c) := by
    have hm : Measurable (fun p : Plane × Plane => f p.2 y * f p.2 p.1) :=
      (hm₁ y).mul hm₂
    refine Integrable.of_bound hm.aestronglyMeasurable (B * B) (ae_of_all _ fun p => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hB₀
  have swap₂ : Integrable (fun p : Plane × Plane => f p.2 p.1 * (∫ y, f p.2 y ∂A))
      (A.prod c) := by
    have hm : Measurable (fun p : Plane × Plane => f p.2 p.1 * (∫ y, f p.2 y ∂A)) :=
      hm₂.mul (hI.comp measurable_snd)
    refine Integrable.of_bound hm.aestronglyMeasurable (B * B) (ae_of_all _ fun p => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB _ _) (hb _) (abs_nonneg _) hB₀
  calc
    _ = ∫ y, ∫ z, f z y * (∫ w, f z w ∂A) ∂c ∂A := by
      exact integral_congr_ae (ae_of_all _ fun y =>
        (integral_integral_swap (swap₁ y)).trans
          (integral_congr_ae (ae_of_all _ fun z => integral_const_mul _ _)))
    _ = ∫ z, ∫ y, f z y * (∫ w, f z w ∂A) ∂A ∂c := integral_integral_swap swap₂
    _ = _ := integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [integral_mul_const, pow_two])

private theorem density_square (η : Mollifier) {r : ℝ} (hr : 0 < r)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (A : Measure Plane) [IsProbabilityMeasure A] :
    pairDensity η l r A = ∫ z in cell l, (∫ y, profile η r l z y ∂A) ^ 2 := by
  obtain ⟨B, hB₀, hB⟩ := profile_bound η hr hl hlt
  let c : Measure Plane := volume.restrict (cell l)
  let _ : IsFiniteMeasure c := KPZ.isFiniteMeasure_cell hl hlt
  have heq : pairPotential η r 1 = rescale r η.autocorr := by
    funext x
    simp only [pairPotential, one_mul]
  have he (y w : Plane) :
      periodize l (rescale r η.autocorr) (y - w) =
        ∫ z, profile η r l z y * profile η r l z w ∂c := by
    simpa only [profile, c, heq, mul_one] using
      (Foundations.Profile.integral_cell_rescale η hr hl 1 y w).symm
  calc
    pairDensity η l r A = ∫ y, ∫ w, ∫ z, profile η r l z y * profile η r l z w ∂c ∂A ∂A :=
      integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun w => he y w))
    _ = _ := integrated_square hB₀ hB (profile_continuous η hr hl).measurable

private theorem weighted_square {J U : Plane → ℝ} (hJ : Integrable J)
    (hJ₀ : ∀ x, 0 ≤ J x) (hJ₁ : ∫ x, J x = 1) (hm : Measurable U)
    {B : ℝ} (hb : ∀ x, |U x| ≤ B) :
    (∫ x, J x * U x) ^ 2 ≤ ∫ x, J x * U x ^ 2 := by
  let m := ∫ x, J x * U x
  have hi {V : Plane → ℝ} (hV : Measurable V) {K : ℝ} (hK : ∀ x, |V x| ≤ K) :
      Integrable (fun x => J x * V x) :=
    (hJ.norm.mul_const K).mono' (hJ.aemeasurable.mul hV.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs (V x)]
        exact mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))
  have hU := hi hm hb
  have hU2 := hi (hm.pow_const 2) (fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  have hn : 0 ≤ ∫ x, J x * (U x - m) ^ 2 :=
    integral_nonneg fun x => mul_nonneg (hJ₀ x) (sq_nonneg _)
  have he (x : Plane) : J x * (U x - m) ^ 2 =
      (J x * U x ^ 2 - (2 * m) * (J x * U x)) + m ^ 2 * J x := by ring
  simp_rw [he] at hn
  change 0 ≤ ∫ x, ((fun z => J z * U z ^ 2) - (fun z => (2 * m) * (J z * U z))) x +
    m ^ 2 * J x at hn
  rw [integral_add (hU2.sub (hU.const_mul _)) (hJ.const_mul _)] at hn
  simp only [Pi.sub_apply] at hn
  rw [integral_sub hU2 (hU.const_mul _), integral_const_mul, integral_const_mul, hJ₁] at hn
  change 0 ≤ (∫ x, J x * U x ^ 2) - 2 * m * m + m ^ 2 * 1 at hn
  linarith only [hn]

public theorem excess_mixture (η : Mollifier) {r : ℝ} (hr : 0 < r)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (hrl : ENNReal.ofReal r ≤ l)
    {s : ℝ} (hs : 1 < s) {h : Height} (hh : IsPeriodic l h) {γ : ℝ} (hγ : 0 < γ) (K : ℝ) :
    max (pairDensity η l r (maximiser s h 0) / γ - K) 0 ≤
      ∫ x, centreDensity s h x * max (pairDensity η l r (maximiser 1 h x) / γ - K) 0 := by
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  have hC' (y : Plane) := (le_abs_self (h y)).trans (hC y)
  let f := profile η r l
  let J := centreDensity s h
  let A (t : ℝ) (x : Plane) := maximiser t h x
  let R (t : ℝ) (x : Plane) := pairDensity η l r (A t x)
  let U (t : ℝ) (z x : Plane) := ∫ y, f z y ∂A t x
  let c : Measure Plane := volume.restrict (cell l)
  let _ : IsFiniteMeasure c := KPZ.isFiniteMeasure_cell hl hlt
  have hJ : Integrable J := centreDensity_integrable hs hC'
  have hJm : Measurable J := by
    exact ((by unfold heatKernel; fun_prop : Measurable (fun x : Plane => heatKernel (s - 1) (0 - x))).mul
      (measurable_heatAverage 1 h.continuous.measurable.exp)).div_const _
  have hJ₀ (x : Plane) : 0 ≤ J x := centreDensity_nonneg hs hC' x
  have hJ₁ : ∫ x, J x = 1 := centreDensity_mass hs hC'
  have hP (t : ℝ) (ht : 0 < t) (x : Plane) : IsProbabilityMeasure (A t x) :=
    maximiser_probability ht h.continuous.measurable hC' x
  have hs₀ := zero_lt_one.trans hs
  obtain ⟨B, hB₀, hB⟩ := profile_bound η hr hl hlt
  have hf : Measurable (fun p : Plane × Plane => f p.1 p.2) :=
    (profile_continuous η hr hl).measurable
  have hU (t : ℝ) (ht : 0 < t) :
      Measurable (fun p : Plane × Plane => U t p.1 p.2) := by
    let Z := heatAverage t (fun y => Real.exp (h y))
    have hz : Measurable Z := measurable_heatAverage t h.continuous.measurable.exp
    have he (p : Plane × Plane) : U t p.1 p.2 =
        (∫ y, heatKernel t (p.2 - y) * (f p.1 y * Real.exp (h y))) / Z p.2 :=
      maximiser_integral_eq ht h.continuous.measurable p.2
        (average_pos ht h.continuous.measurable hC' _) _
    simp_rw [he]
    apply Measurable.div _ (hz.comp measurable_snd)
    have hm : Measurable (fun p : (Plane × Plane) × Plane =>
        heatKernel t (p.1.2 - p.2) * (f p.1.1 p.2 * Real.exp (h p.2))) := by
      unfold heatKernel
      fun_prop (disch := assumption)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable
  have hb (t : ℝ) (ht : 0 < t) (z x : Plane) : |U t z x| ≤ B := by
    let := hP t ht x
    exact KPZ.abs_integral_le_const (hB z)
  have hR (t : ℝ) (ht : 0 < t) (x : Plane) : R t x = ∫ z, U t z x ^ 2 ∂c := by
    let := hP t ht x
    exact density_square η hr hl hlt (A t x)
  have hswap : Integrable (fun p : Plane × Plane => J p.2 * U 1 p.1 p.2 ^ 2)
      (c.prod volume) := by
    have hmajor : Integrable (fun p : Plane × Plane => |J p.2| * B ^ 2)
        (c.prod volume) := (hJ.abs.mul_const _).comp_snd c
    refine hmajor.mono' (((hJm.comp measurable_snd).mul
      ((hU 1 one_pos).pow_const 2)).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb 1 one_pos _ _) 2)
      (abs_nonneg _)
  have hmean : R s 0 ≤ ∫ x, J x * R 1 x := by
    rw [hR s hs₀]
    simp_rw [hR 1 one_pos]
    simp_rw [← integral_const_mul]
    rw [← integral_integral_swap hswap]
    apply integral_mono
    · exact Integrable.of_bound (((hU s hs₀).comp
        (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable (B ^ 2)
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb s hs₀ z 0) 2)
    · exact hswap.integral_prod_left
    · intro z
      change U s z 0 ^ 2 ≤ ∫ y, J y * U 1 z y ^ 2
      have hm : Measurable (fun y : Plane => f z y) := by
        have H := hf.comp (show Measurable (fun y : Plane => (z, y)) from
          measurable_const.prodMk measurable_id)
        simpa only [Function.comp_def] using H
      have hmix : U s z 0 = ∫ x, J x * U 1 z x := mix_maximiser_integral hs hC' hm (hB z)
      rw [hmix]
      have hmu : Measurable (U 1 z) := by
        have H := (hU 1 one_pos).comp (show Measurable (fun y : Plane => (z, y)) from
          measurable_const.prodMk measurable_id)
        simpa only [Function.comp_def] using H
      exact weighted_square hJ hJ₀ hJ₁ hmu (hb 1 one_pos z)
  have hRm : Measurable (R 1) := by
    have hm : Measurable (fun p : Plane × Plane => U 1 p.2 p.1 ^ 2) := by
      have H := ((hU 1 one_pos).pow_const 2).comp
        (show Measurable (Prod.swap : Plane × Plane → Plane × Plane) from measurable_swap)
      simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using H
    have H := (hm.stronglyMeasurable.integral_prod_right' (ν := c)).measurable
    exact (show (fun x => ∫ z, U 1 z x ^ 2 ∂c) = R 1 from funext (fun x => (hR 1 one_pos x).symm)) ▸ H
  let Q := rescale r η.autocorr 0
  have hRb (x : Plane) : R 1 x ≤ Q := by
    let := hP 1 one_pos x
    simpa only [Q, rescale, smul_zero, inv_pow] using pairDensity_le η hr hl hrl (A 1 x)
  have hR₀ (x : Plane) : 0 ≤ R 1 x := pairDensity_nonneg η r l _
  have hRi : Integrable (fun x => J x * R 1 x) :=
    (hJ.mul_const Q).mono' (hJ.aemeasurable.mul hRm.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hJ₀ x) (hR₀ x))]
        exact mul_le_mul_of_nonneg_left (hRb x) (hJ₀ x))
  have hEi : Integrable (fun x => J x * max (R 1 x / γ - K) 0) :=
    (hJ.mul_const (max (Q / γ - K) 0)).mono'
      ((hJm.mul (((hRm.div_const γ).sub_const K).max measurable_const)).aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hJ₀ x) (le_max_right _ _))]
        exact mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub_right (div_le_div_of_nonneg_right (hRb x) hγ.le) K) le_rfl) (hJ₀ x))
  apply max_le
  · have hlim : (∫ x, J x * R 1 x) / γ - K ≤
        ∫ x, J x * max (R 1 x / γ - K) 0 := calc
      _ = ∫ x, J x * R 1 x / γ - J x * K := by
        rw [integral_sub (hRi.div_const _) (hJ.mul_const _),
          integral_div, integral_mul_const, hJ₁, one_mul]
      _ ≤ _ := integral_mono ((hRi.div_const _).sub (hJ.mul_const _)) hEi fun x => by
        rw [mul_div_assoc, ← mul_sub]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hJ₀ x)
    exact (sub_le_sub_right (div_le_div_of_nonneg_right hmean hγ.le) K).trans hlim
  · exact integral_nonneg fun x => mul_nonneg (hJ₀ x) (le_max_right _ _)

end KPZ.Energy
