module

import KPZ.Proofs.Common.ObservationTime
public import KPZ.Proofs.Sec07.Skew.SpectralCoefficient
import KPZ.Proofs.Sec07.Skew.SpectralBounds
import KPZ.Proofs.Sec07.Skew.LowModes
import KPZ.Proofs.Sec07.Skew.StationaryPairing
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw
import KPZ.Proofs.Foundations.LinearField.Torus
import KPZ.Proofs.Sec07.Covariance.LowModes
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The numerical coefficient from the Fourier computation and its uniform
short-time bounds, Steps 2 and 3 of the proof of Lemma 7.4. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Skew

open Covariance Foundations.LinearField

private abbrev Mode := Fin 2 → ℤ

/-- The order-(v^2) expression at lag `t` in (7.6). -/
@[expose] public noncomputable def spectralSkewAt (η : Mollifier) (ψ : MatrixBump)
    (d : ℝ) (l : ℝ≥0∞) (t : ℝ) : ℝ :=
  (l.toReal ^ 4)⁻¹ * ∑' u : (Fin 2 → ℤ) × (Fin 2 → ℤ),
    let k := angularFrequency l (-(u.1+u.2))
    let p := angularFrequency l u.1
    let q := angularFrequency l u.2
    currentWeight η ψ d k p q * timeKernel (‖k‖^2/2) ((‖p‖^2+‖q‖^2)/2) t

/-- The common numerical family obtained by averaging the Fourier expression
over the observation time. -/
@[expose] public noncomputable def spectralSkewNormalization (η : Mollifier) (ψ : MatrixBump)
    (d : ℝ) (l : ℝ≥0∞) (τ : ℝ) : ℝ :=
  ∫ t, spectralSkewAt η ψ d l t ∂scaledObservationTimeLaw τ

private noncomputable def weight (η : Mollifier) (ψ : MatrixBump) (d : ℝ) (l : ℝ≥0∞)
    (u : Mode × Mode) : ℝ :=
  currentWeight η ψ d (angularFrequency l (-(u.1+u.2)))
    (angularFrequency l u.1) (angularFrequency l u.2)

private noncomputable def totalSq (l : ℝ≥0∞) (u : Mode × Mode) : ℝ :=
  totalFrequencySq (angularFrequency l (-(u.1+u.2)))
    (angularFrequency l u.1) (angularFrequency l u.2)

private theorem totalSq_nonneg (l : ℝ≥0∞) (u : Mode × Mode) : 0 ≤ totalSq l u := by
  unfold totalSq totalFrequencySq
  positivity

private theorem weighted_sum_bound (η : Mollifier) (ψ : MatrixBump) :
    ∃ D : ℝ, 0 < D ∧ ∀ d : ℝ, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      let w := weight η ψ d l
      let g := fun u => |w u| * (1 + totalSq l u)
      Summable g ∧ Summable (fun u => |w u|) ∧ (l.toReal ^ 4)⁻¹ * (∑' u, g u) ≤ D := by
  obtain ⟨C, hC, h⟩ := weight_planeEnvelope η ψ
  let E := (17 ^ 3 * ∫ x, planeEnvelope x) / ((2 * Real.pi) ^ 2)
  refine ⟨C * E^2 + 1, by positivity, ?_⟩
  intro d l hl hlt w g
  let δ := 2 * Real.pi / l.toReal
  let k := angularFrequency l
  let F := fun m => planeEnvelope (k m)
  have he := grid_envelope (angularStep_pos hl hlt) (angularStep_le_eight hl hlt)
  have hF : Summable F := he.1
  have hE : (l.toReal ^ 2)⁻¹ * (∑' m, F m) ≤ E := by
    have hL : l.toReal ≠ 0 := (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
    have hδ : (l.toReal ^ 2)⁻¹ = ((2 * Real.pi)^2)⁻¹ * δ^2 := by
      unfold δ
      field_simp [Real.pi_ne_zero, hL]
    rw [hδ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left he.2 (by positivity)).trans_eq (by unfold E; ring)
  have hF₀ (m : Mode) : 0 ≤ F m := planeEnvelope_nonneg _
  have hg (u : Mode × Mode) : g u ≤ C * (F u.1 * F u.2) := by
    change |weight η ψ d l u| * (1 + totalSq l u) ≤ _
    simpa only [weight, totalSq, k, F, frequency_neg, frequency_add] using h d (k u.1) (k u.2)
  have hg₀ (u : Mode × Mode) : 0 ≤ g u :=
    mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (totalSq_nonneg _ _))
  have hs := (hF.mul_of_nonneg hF hF₀ hF₀).mul_left C
  have hsum : Summable g := Summable.of_nonneg_of_le hg₀ hg hs
  have hsmall (u : Mode × Mode) : |w u| ≤ g u :=
    le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (totalSq_nonneg _ _))
  refine ⟨hsum, Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hsmall hsum, ?_⟩
  have hsum' : (∑' u : Mode × Mode, F u.1 * F u.2) = (∑' m, F m)^2 := by
    rw [pow_two]
    exact (hF.hasSum.mul hF.hasSum (hF.mul_of_nonneg hF hF₀ hF₀)).tsum_eq
  calc
    _ ≤ (l.toReal ^ 4)⁻¹ * (∑' u : Mode × Mode, C * (F u.1 * F u.2)) :=
      mul_le_mul_of_nonneg_left (hsum.tsum_le_tsum hg hs) (by positivity)
    _ = C * ((l.toReal ^ 2)⁻¹ * (∑' m, F m)) ^ 2 := by
      rw [tsum_mul_left, hsum', mul_pow, ← inv_pow]
      ring
    _ ≤ C * E^2 + 1 := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hE 2) hC).trans (by linarith)
      exact mul_nonneg (by positivity) (tsum_nonneg hF₀)

private theorem timeKernel_continuous (a b : ℝ) : Continuous (timeKernel a b) := by
  have h : timeKernel a b = fun t => Real.exp (-a*t) *
      ∫ s in (0 : ℝ)..t, Real.exp ((a-b)*s) := by
    funext t
    rw [timeKernel, ← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h]
  exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (-a*t))).mul
    (intervalIntegral.continuous_primitive
      (fun u v => (by fun_prop : Continuous (fun s : ℝ => Real.exp ((a-b)*s))).intervalIntegrable u v) 0)

private theorem spectralSkewAt_measurable (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    (l : ℝ≥0∞) : Measurable (spectralSkewAt η ψ d l) := by
  unfold spectralSkewAt
  refine measurable_const.mul (Measurable.tsum fun u => ?_)
  exact (timeKernel_continuous _ _).measurable.const_mul _

private noncomputable def slope (η : Mollifier) (ψ : MatrixBump)
    (d : ℝ) (l : ℝ≥0∞) : ℝ :=
  (l.toReal ^ 4)⁻¹ * ∑' u, weight η ψ d l u

private def swapCoords : Mode ↪ Mode where
  toFun m := ![m 1, m 0]
  inj' := by
    intro m n h
    funext i
    fin_cases i
    · exact congrFun h 1
    · exact congrFun h 0

private theorem angular_swap (l : ℝ≥0∞) (m : Mode) :
    angularFrequency l (swapCoords m) 0 = angularFrequency l m 1 ∧
      angularFrequency l (swapCoords m) 1 = angularFrequency l m 0 := by
  constructor <;> rfl

private def cyclePair : Mode × Mode ≃ Mode × Mode where
  toFun u := (u.2, -(u.1+u.2))
  invFun u := (-(u.1+u.2), u.1)
  left_inv u := Prod.ext (by dsimp only; abel) rfl
  right_inv u := Prod.ext rfl (by dsimp only; abel)

private theorem cycle_weight_summable (η : Mollifier) (ψ : MatrixBump) (d : ℝ) (l : ℝ≥0∞)
    (hs : Summable (weight η ψ d l)) :
    Summable (fun u : Mode × Mode =>
      cyclicWeight η ψ d (angularFrequency l (-(u.1+u.2))) (angularFrequency l u.1)
        (angularFrequency l u.2)) := by
  let w := weight η ψ d l
  let k := angularFrequency l
  have hc : Summable (w ∘ cyclePair) := cyclePair.summable_iff.mpr hs
  have hc' : Summable ((w ∘ cyclePair) ∘ cyclePair) := cyclePair.summable_iff.mpr hc
  refine (((hs.add hc).add hc').mul_right (3⁻¹ : ℝ)).congr fun u => ?_
  have hu : -(u.2 + -(u.1 + u.2)) = u.1 := by abel
  have hv : -(-(u.1 + u.2) + u.1) = u.2 := by abel
  simp only [w, weight, Function.comp_apply, cyclePair, Equiv.coe_fn_mk, hu, hv]
  let a := k (-(u.1+u.2))
  let p := k u.1
  let q := k u.2
  change (currentWeight η ψ d a p q + currentWeight η ψ d p q a +
    currentWeight η ψ d q a p) * 3⁻¹ = cyclicWeight η ψ d a p q
  have hb₁ : bumpProduct ψ p q a = bumpProduct ψ a p q := by unfold bumpProduct; ring
  have hb₂ : bumpProduct ψ q a p = bumpProduct ψ a p q := by unfold bumpProduct; ring
  have hM₁ : totalFrequencySq p q a = totalFrequencySq a p q := by unfold totalFrequencySq; ring
  have hM₂ : totalFrequencySq q a p = totalFrequencySq a p q := by unfold totalFrequencySq; ring
  dsimp only [currentWeight, cyclicWeight]
  rw [hb₁, hb₂, hM₁, hM₂, div_eq_mul_inv (2 * bumpProduct ψ a p q),
    mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

private theorem slope_lower :
    ∃ b : ℝ, 0 < b ∧ ∀ (η : Mollifier) (ψ : MatrixBump) (d : ℝ), d ∈ Icc 0 1 →
      ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → Summable (weight η ψ d l) → b ≤ slope η ψ d l := by
  obtain ⟨B, hB, h⟩ := cyclicWeight_low_modes
  refine ⟨B / (4 * Real.pi)^2, by positivity, ?_⟩
  intro η ψ d hd l hl hlt hs
  obtain ⟨S, hcard, hS⟩ := skew_lowMode_count hl hlt
  let k := angularFrequency l
  let a := fun u : Mode × Mode => cyclicWeight η ψ d (k (-(u.1+u.2))) (k u.1) (k u.2)
  have ha : Summable a := cycle_weight_summable η ψ d l hs
  have hterm (u : Mode × Mode) (hu : u ∈ S.product (S.map swapCoords)) : B ≤ a u := by
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hu
    obtain ⟨n, hn, hnq⟩ := Finset.mem_map.mp hq
    have hpn := hS u.1 hp
    have hqn := hS n hn
    have hq₀ : (k u.2) 0 ∈ Icc 0 1 := by rw [← hnq, (angular_swap l n).1]; exact hqn.2.2
    have hq₁ : (k u.2) 1 ∈ Icc 1 (1 + 2 * Real.pi) := by
      rw [← hnq, (angular_swap l n).2]
      exact ⟨hqn.1, hqn.2.1⟩
    change B ≤ cyclicWeight η ψ d (k (-(u.1 + u.2))) (k u.1) (k u.2)
    dsimp only [k]
    rw [frequency_neg, frequency_add]
    exact h η ψ d hd (k u.1) (k u.2) ⟨hpn.1, hpn.2.1⟩ hpn.2.2 hq₁ hq₀
  have hS₂ : (S.card : ℝ)^2 * B ≤ ∑' u, a u := by
    calc
      _ = ∑ _u ∈ S.product (S.map swapCoords), B := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.product_eq_sprod, Finset.card_product, Finset.card_map, Nat.cast_mul, pow_two]
      _ ≤ ∑ u ∈ S.product (S.map swapCoords), a u := Finset.sum_le_sum hterm
      _ ≤ _ := ha.sum_le_tsum _ (fun _ _ => cyclicWeight_nonneg η ψ d _ _ _)
  have hL : l.toReal ≠ 0 := (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
  unfold slope
  have hh : (∑' u, weight η ψ d l u) = ∑' u, a u := tsum_currentWeight_eq_cyclic η ψ d l hs
  rw [hh]
  calc
    _ = (l.toReal ^ 4)⁻¹ * ((l.toReal ^ 2 / (4 * Real.pi))^2 * B) := by
      field_simp [hL, Real.pi_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard 2) hB.le).trans hS₂)
      (by positivity)

private theorem weighted_kernel_error {I : Type*} (w K M : I → ℝ)
    {R D t : ℝ} (hR : 0 ≤ R)
    (hg : Summable (fun u => |w u| * (1 + M u)))
    (hw : Summable (fun u => |w u|))
    (hD : R * (∑' u, |w u| * (1 + M u)) ≤ D)
    (hK : ∀ u, 0 ≤ K u ∧ 0 ≤ t - K u ∧ t - K u ≤ M u * (t^2/4)) :
    |R * (∑' u, w u * K u) - t * (R * ∑' u, w u)| ≤ D * t^2 / 4 := by
  have hnK (u : I) : ‖w u * K u‖ ≤ |w u| * t := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hK u).1]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (hK u).2.1) (abs_nonneg _)
  have hs : Summable (fun u => w u * K u) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnK (hw.mul_right t)).of_norm
  have hwb := Summable.of_norm (f := w) hw
  have hb (u : I) : ‖w u * K u - w u * t‖ ≤ (|w u| * (1 + M u)) * (t^2/4) := by
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp (hK u).2.1)), neg_sub]
    calc
      _ ≤ |w u| * (M u * (t^2/4)) := mul_le_mul_of_nonneg_left (hK u).2.2 (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left zero_le_one) (by positivity)) (abs_nonneg _)
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hg.mul_right (t^2/4))
  have he : R * (∑' u, w u * K u) - t * (R * ∑' u, w u) =
      R * (∑' u, (w u * K u - w u * t)) := by
    rw [hs.tsum_sub (hwb.mul_right t), tsum_mul_right]
    ring
  rw [he, abs_mul, abs_of_nonneg hR]
  calc
    _ ≤ R * (∑' u, ‖w u * K u - w u * t‖) :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) hR
    _ ≤ R * (∑' u, (|w u| * (1 + M u)) * (t^2/4)) :=
      mul_le_mul_of_nonneg_left (hn.tsum_le_tsum hb (hg.mul_right _)) hR
    _ = (R * (∑' u, |w u| * (1 + M u))) * (t^2/4) := by rw [tsum_mul_right, mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hD (by positivity)).trans_eq (by ring)

private theorem spectral_skewAt_error (η : Mollifier) (ψ : MatrixBump) {D : ℝ}
    (d : ℝ) (l : ℝ≥0∞)
    (hg : Summable (fun u => |weight η ψ d l u| * (1 + totalSq l u)))
    (hw : Summable (fun u => |weight η ψ d l u|))
    (hD : (l.toReal^4)⁻¹ * (∑' u, |weight η ψ d l u| * (1 + totalSq l u)) ≤ D)
    {t : ℝ} (ht : 0 ≤ t) :
    |spectralSkewAt η ψ d l t - t * slope η ψ d l| ≤ D * t^2 / 4 := by
  let k := angularFrequency l
  let K := fun u : Mode × Mode => timeKernel (‖k (-(u.1+u.2))‖^2 / 2)
    ((‖k u.1‖^2 + ‖k u.2‖^2) / 2) t
  have hK (u : Mode × Mode) : 0 ≤ K u ∧ 0 ≤ t - K u ∧ t - K u ≤ totalSq l u * (t^2/4) := by
    have he := timeKernel_error (a := ‖k (-(u.1+u.2))‖^2/2)
      (b := (‖k u.1‖^2 + ‖k u.2‖^2)/2) (by positivity) (by positivity) ht
    have hp : 0 ≤ K u := by
      unfold K timeKernel
      exact intervalIntegral.integral_nonneg ht (fun _ _ => (Real.exp_pos _).le)
    refine ⟨hp, he.1, ?_⟩
    exact he.2.trans_eq (by unfold totalSq totalFrequencySq k; ring)
  exact weighted_kernel_error (weight η ψ d l) K (totalSq l)
    (by positivity : 0 ≤ (l.toReal^4)⁻¹) hg hw hD hK

private theorem slope_abs_le (η : Mollifier) (ψ : MatrixBump) (d : ℝ) (l : ℝ≥0∞)
    {D : ℝ} (hg : Summable (fun u => |weight η ψ d l u| * (1 + totalSq l u)))
    (hw : Summable (fun u => |weight η ψ d l u|))
    (hD : (l.toReal^4)⁻¹ * (∑' u, |weight η ψ d l u| * (1 + totalSq l u)) ≤ D) :
    |slope η ψ d l| ≤ D := by
  let w := weight η ψ d l
  let R : ℝ := (l.toReal^4)⁻¹
  have hR : 0 ≤ R := by unfold R; positivity
  change |R * ∑' u, w u| ≤ D
  rw [abs_mul, abs_of_nonneg hR]
  have hh : Summable (fun u => ‖w u‖) := hw
  have hn : |∑' u, w u| ≤ ∑' u, |w u| := norm_tsum_le_tsum_norm hh
  calc
    _ ≤ R * (∑' u, |w u|) := mul_le_mul_of_nonneg_left hn hR
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hw.tsum_le_tsum
      (fun u => le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (totalSq_nonneg l u)))
      hg) hR).trans hD

private theorem spectral_normalization_error (η : Mollifier) (ψ : MatrixBump)
    {D : ℝ} (hD₀ : 0 ≤ D) (d : ℝ) (l : ℝ≥0∞)
    (hg : Summable (fun u => |weight η ψ d l u| * (1 + totalSq l u)))
    (hw : Summable (fun u => |weight η ψ d l u|))
    (hD : (l.toReal^4)⁻¹ * (∑' u, |weight η ψ d l u| * (1 + totalSq l u)) ≤ D)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (spectralSkewAt η ψ d l) (scaledObservationTimeLaw τ) ∧
      |spectralSkewNormalization η ψ d l τ - τ * meanObservationTime * slope η ψ d l| ≤ D * τ^2 / 4 := by
  let β := scaledObservationTimeLaw τ
  let : IsProbabilityMeasure β := KPZ.scaledObservationTimeLaw_probability τ
  let S := spectralSkewAt η ψ d l
  let b := slope η ψ d l
  let E := fun t => S t - t * b
  have hEm : Measurable E := (spectralSkewAt_measurable η ψ d l).sub (measurable_id.mul_const _)
  have he (t : ℝ) (ht : t ∈ Icc 0 τ) : |E t| ≤ D*τ^2/4 :=
    (spectral_skewAt_error η ψ d l hg hw hD ht.1).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) hD₀)
        (by norm_num))
  have hEI : Integrable E β := memLp_one_iff_integrable.mp
    (MemLp.of_bound hEm.aestronglyMeasurable _ ((KPZ.scaledObservationTimeLaw_ae_mem hτ).mono he))
  have htI : Integrable (fun t : ℝ => t) β := memLp_one_iff_integrable.mp
    (MemLp.of_bound measurable_id.aestronglyMeasurable τ
      ((KPZ.scaledObservationTimeLaw_ae_mem hτ).mono fun _ ht => by
        rw [Real.norm_of_nonneg ht.1]
        exact ht.2))
  have hS : Integrable S β := by
    refine (hEI.add (htI.mul_const b)).congr (Filter.Eventually.of_forall fun t => ?_)
    change S t - t*b + t*b = S t
    exact sub_add_cancel _ _
  refine ⟨hS, ?_⟩
  have hI : (∫ t, E t ∂β) = spectralSkewNormalization η ψ d l τ -
      τ * meanObservationTime * b := by
    unfold E spectralSkewNormalization
    rw [integral_sub hS (htI.mul_const b), integral_mul_const, scaledObservation_mean]
  rw [← hI, ← Real.norm_eq_abs]
  have hnorm := norm_integral_le_of_norm_le_const (μ := β) (f := E)
    ((KPZ.scaledObservationTimeLaw_ae_mem hτ).mono he)
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using hnorm

public theorem spectralSkewAt_integrable (η : Mollifier) (ψ : MatrixBump) (d : ℝ)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (spectralSkewAt η ψ d l) (scaledObservationTimeLaw τ) := by
  obtain ⟨D, hD, h⟩ := weighted_sum_bound η ψ
  obtain ⟨hg, hw, hbound⟩ := h d l hl hlt
  exact (spectral_normalization_error η ψ hD.le d l hg hw hbound hτ).1

/-- Uniform short-time bounds on the Fourier expression. -/
public theorem spectralSkewNormalization_bounds (η : Mollifier) (ψ : MatrixBump) :
    ∃ τ₀ c C : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < c ∧ c ≤ C ∧
      ∀ τ ∈ Ioc (0 : ℝ) τ₀, ∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        c * τ ≤ spectralSkewNormalization η ψ d l τ ∧
          spectralSkewNormalization η ψ d l τ ≤ C * τ := by
  obtain ⟨B, hB, hlow⟩ := slope_lower
  obtain ⟨D, hD, h⟩ := weighted_sum_bound η ψ
  let b := meanObservationTime
  have hb : 0 < b := Foundations.observationTimeLawFacts.2.2.2.2
  let τ₀ := min 1 (b * B / (D+1))
  let c := b * B / 2
  let C := c + b*D + D
  have hc : 0 < c := by unfold c; positivity
  refine ⟨τ₀, c, C, lt_min zero_lt_one (by positivity), min_le_left _ _, hc, ?_, ?_⟩
  · unfold C
    linarith only [mul_nonneg hb.le hD.le, hD.le]
  intro τ hτ d hd l hl hlt
  obtain ⟨hg, hw, hbound⟩ := h d l hl hlt
  have hbl := hlow η ψ d ⟨hd.1.le, hd.2⟩ l hl hlt
    (Summable.of_norm (f := weight η ψ d l) hw)
  have hbu := (le_abs_self _).trans (slope_abs_le η ψ d l hg hw hbound)
  have hErr := (spectral_normalization_error η ψ hD.le d l hg hw hbound hτ.1.le).2
  have hτ₁ := hτ.2.trans (min_le_left (1 : ℝ) (b*B/(D+1)))
  have hτ₂ := (le_div_iff₀ (by positivity : 0 < D+1)).mp
    (hτ.2.trans (min_le_right (1 : ℝ) (b*B/(D+1))))
  have hSmall : D*τ^2/4 ≤ c*τ := by
    have h := mul_le_mul_of_nonneg_right hτ₂ hτ.1.le
    unfold c
    linarith only [h, sq_nonneg τ, mul_nonneg hb.le (mul_nonneg hB.le hτ.1.le)]
  have hLarge : D*τ^2/4 ≤ D*τ := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hτ.1.le hτ₁) hD.le
    linarith only [hh, mul_nonneg hD.le hτ.1.le]
  rw [abs_le] at hErr
  have hmain₁ := mul_le_mul_of_nonneg_left hbl (mul_nonneg hτ.1.le hb.le)
  have hmain₂ := mul_le_mul_of_nonneg_left hbu (mul_nonneg hτ.1.le hb.le)
  change -(D*τ^2/4) ≤ spectralSkewNormalization η ψ d l τ -
      τ*b*slope η ψ d l ∧ _ at hErr
  constructor
  · unfold c at hSmall ⊢
    linarith only [hErr.1, hmain₁, hSmall]
  · unfold C
    linarith only [hErr.2, hmain₂, hLarge, mul_nonneg hc.le hτ.1.le]

end KPZ.Skew
