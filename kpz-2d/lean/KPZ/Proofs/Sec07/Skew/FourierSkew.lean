module

public import KPZ.Proofs.Sec07.Skew.NumericalNormalization
import KPZ.Proofs.Sec07.Skew.Readouts
public import KPZ.Proofs.Sec07.Skew.MixedMoments
import KPZ.Proofs.Sec07.Skew.ModeTime
import KPZ.Proofs.Sec07.Skew.Cyclic
import KPZ.Proofs.Sec07.Covariance.TestTransform
import KPZ.Proofs.Sec07.Entries.Numerator

/-! The Fourier identification of the quadratic correction in the signed entry,
Steps 1 and 2 of the proof of Lemma 7.4. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Skew

open Foundations.LinearField
open Covariance (angularTransform)

private abbrev Mode := Fin 2 → ℤ

/-- The order-four expression in the two orders of observation, after removing
the terms depending only on the present linear fields. -/
@[expose] public noncomputable def skewCorrectionAt (η : Mollifier) (ψ : MatrixBump)
    (d : ℝ) {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) : ℝ :=
  let f := radialTestNumerator ψ
  let g := directionalTestNumerator η ψ d
  let X := linearPairing η d ξ
  let Q := correctionPairing η d ξ
  ∑ i : Fin 2,
    ((∫ ω, Q f t ω * (X (g i) 0 ω * X (g i) 0 ω) ∂P) -
      (∫ ω, Q f 0 ω * (X (g i) t ω * X (g i) t ω) ∂P) +
      2 * ((∫ ω, Q (g i) 0 ω * (X f t ω * X (g i) 0 ω) ∂P) -
        (∫ ω, Q (g i) t ω * (X f 0 ω * X (g i) t ω) ∂P)))

private noncomputable def testModes (η : Mollifier) (ψ : MatrixBump) (d : ℝ) (i : Fin 2)
    (k p q : Plane) : ℂ :=
  angularTransform (radialTestNumerator ψ) (-k) *
    angularTransform (directionalTestNumerator η ψ d i) (-p) *
    angularTransform (directionalTestNumerator η ψ d i) (-q)

private noncomputable def timeWeight (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (k p q : Plane) (t r₁ r₂ : ℝ) : ℝ :=
  contractedPair η d p q / (l.toReal ^ 4 * (‖p‖^2 * ‖q‖^2)) *
    pastTripleTime (‖k‖^2/2) (‖p‖^2/2) (‖q‖^2/2) t r₁ r₂

private def swapRadial : Mode × Mode ≃ Mode × Mode where
  toFun u := (-(u.1+u.2),u.2)
  invFun u := (-(u.1+u.2),u.2)
  left_inv u := Prod.ext (by dsimp only; abel) rfl
  right_inv u := Prod.ext (by dsimp only; abel) rfl

private theorem radial_sum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (i : Fin 2) (t r₁ r₂ : ℝ) :
    let f := radialTestNumerator ψ
    let g := directionalTestNumerator η ψ d i
    HasSum (fun u : Mode × Mode =>
      let k := angularFrequency l (-(u.1+u.2))
      let p := angularFrequency l u.1
      let q := angularFrequency l u.2
      if u.1 = 0 ∨ u.2 = 0 ∨ u.1 + u.2 = 0 then 0 else
        testModes η ψ d i k p q * (timeWeight η d l k p q t r₁ r₂ : ℂ))
      ((∫ ω, correctionPairing η d ξ f t ω *
        (linearPairing η d ξ g r₁ ω * linearPairing η d ξ g r₂ ω) ∂P : ℝ) : ℂ) := by
  let f := radialTestNumerator ψ
  let g := directionalTestNumerator η ψ d i
  have hf : Function.support f ⊆ Metric.closedBall 0 (5/16) :=
    (KPZ.Covariance.radial_support ψ).trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hg := KPZ.MatrixEntryProof.test_support η ψ hd.1 hd.2 i
  have hfp := (radial_test_data ψ hl hlt).1.continuous
  have hgp := (directional_test_data η ψ hd hl hlt i).1.continuous
  obtain ⟨hg₁, hg₂⟩ := KPZ.MatrixEntryProof.test_regular η ψ hd.1 i
  have hgi : Integrable g :=  hg₁.continuous.integrable_of_hasCompactSupport hg₂
  have h := tested_correction_mixed_moment η hd hl hlt hξ hf hg hg hfp hgp hgp hgi hgi t r₁ r₂
  refine h.congr_fun fun u => ?_
  rw [past_mode_integral]
  dsimp only
  split_ifs with hu
  · rw [mul_zero]
  · simp only [testModes, timeWeight, frequency_neg, norm_neg, neg_neg, f]

private theorem direction_sum_left {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (i : Fin 2) (t r₁ r₂ : ℝ) :
    let f := radialTestNumerator ψ
    let g := directionalTestNumerator η ψ d i
    HasSum (fun u : Mode × Mode =>
      let k := angularFrequency l (-(u.1+u.2))
      let p := angularFrequency l u.1
      let q := angularFrequency l u.2
      if u.1 = 0 ∨ u.2 = 0 ∨ u.1 + u.2 = 0 then 0 else
        testModes η ψ d i k p q * (timeWeight η d l p k q t r₁ r₂ : ℂ))
      ((∫ ω, correctionPairing η d ξ g t ω *
        (linearPairing η d ξ f r₁ ω * linearPairing η d ξ g r₂ ω) ∂P : ℝ) : ℂ) := by
  let f := radialTestNumerator ψ
  let g := directionalTestNumerator η ψ d i
  obtain ⟨hf₁, hf₂⟩ := KPZ.Covariance.radial_regular ψ
  have hf : Function.support f ⊆ Metric.closedBall 0 (5/16) :=
    (KPZ.Covariance.radial_support ψ).trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hg := KPZ.MatrixEntryProof.test_support η ψ hd.1 hd.2 i
  have hfp := (radial_test_data ψ hl hlt).1.continuous
  have hgp := (directional_test_data η ψ hd hl hlt i).1.continuous
  obtain ⟨hg₁, hg₂⟩ := KPZ.MatrixEntryProof.test_regular η ψ hd.1 i
  have hfi : Integrable f :=  hf₁.continuous.integrable_of_hasCompactSupport hf₂
  have hgi : Integrable g :=  hg₁.continuous.integrable_of_hasCompactSupport hg₂
  have h := tested_correction_mixed_moment η hd hl hlt hξ hg hf hg hgp hfp hgp hfi hgi t r₁ r₂
  refine (swapRadial.hasSum_iff.mpr h).congr_fun fun u => ?_
  simp only [Function.comp_apply, swapRadial, Equiv.coe_fn_mk]
  rw [past_mode_integral]
  have he : -(u.1+u.2) + u.2 = -u.1 := by abel
  simp only [he, neg_eq_zero]
  by_cases hu : u.1 = 0 ∨ u.2 = 0 ∨ u.1 + u.2 = 0
  · have hu' : u.1 + u.2 = 0 ∨ u.2 = 0 ∨ u.1 = 0 := by tauto
    simp only [ite_eq_left hu, ite_eq_left hu', mul_zero]
  · have hu' : ¬ (u.1 + u.2 = 0 ∨ u.2 = 0 ∨ u.1 = 0) := by tauto
    simp only [ite_eq_right hu, ite_eq_right hu', testModes, timeWeight, frequency_neg, norm_neg, neg_neg, f]
    ring

private theorem direction_sum_right {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (i : Fin 2) (t r₁ r₂ : ℝ) :
    let f := radialTestNumerator ψ
    let g := directionalTestNumerator η ψ d i
    HasSum (fun u : Mode × Mode =>
      let k := angularFrequency l (-(u.1+u.2))
      let p := angularFrequency l u.1
      let q := angularFrequency l u.2
      if u.1 = 0 ∨ u.2 = 0 ∨ u.1 + u.2 = 0 then 0 else
        testModes η ψ d i k p q * (timeWeight η d l q k p t r₁ r₂ : ℂ))
      ((∫ ω, correctionPairing η d ξ g t ω *
        (linearPairing η d ξ f r₁ ω * linearPairing η d ξ g r₂ ω) ∂P : ℝ) : ℂ) := by
  have h := direction_sum_left η ψ hd hl hlt hξ i t r₁ r₂
  refine ((Equiv.prodComm Mode Mode).hasSum_iff.mpr h).congr_fun fun u => ?_
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    add_comm u.2 u.1]
  by_cases h : u.1 = 0 ∨ u.2 = 0 ∨ u.1 + u.2 = 0
  · have h' : u.2 = 0 ∨ u.1 = 0 ∨ u.1 + u.2 = 0 := by tauto
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ (u.2 = 0 ∨ u.1 = 0 ∨ u.1 + u.2 = 0) := by tauto
    rw [ite_eq_right h, ite_eq_right h']
    unfold testModes
    ring

private theorem cosine_neg (η : Mollifier) (k : Plane) :
    cosineTransform η (-k) = cosineTransform η k := by
  simp only [cosineTransform, inner_neg_left, Real.cos_neg]

private theorem sum_testModes (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : 0 < d)
    (k p q : Plane) :
    (∑ i : Fin 2, testModes η ψ d i k p q) =
      ((bumpProduct ψ k p q * contractedPair η d p q * ‖k‖^2 * ‖p‖^2 * ‖q‖^2 : ℝ) : ℂ) := by
  have he (z : Plane) (i : Fin 2) :
      angularTransform (directionalTestNumerator η ψ d i) (-z) =
        -(z i : ℂ) * Complex.I * ((‖z‖^2 : ℝ) : ℂ) *
          (cosineTransform η (d • z) : ℂ)^2 * (cosineTransform ψ.val z : ℂ)^2 := by
    rw [Skew.test_transform η ψ hd i, PiLp.neg_apply, Complex.ofReal_neg, norm_neg, smul_neg,
      cosine_neg, cosine_neg]
  have hi : ⟪p,q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Fin.sum_univ_two]
    ring
  simp only [testModes, KPZ.Covariance.radial_transform, he, norm_neg, cosine_neg, Fin.sum_univ_two,
    bumpProduct, contractedPair, cutoffFactor, hi, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_add, Complex.ofReal_pow]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem contracted_comm (η : Mollifier) (d : ℝ) (p q : Plane) :
    contractedPair η d p q = contractedPair η d q p := by
  unfold contractedPair
  rw [real_inner_comm p q]
  ring

private theorem weighted_time_difference (η : Mollifier) (ψ : MatrixBump) (d : ℝ) {l : ℝ≥0∞}
    (hL : l.toReal ≠ 0) {k p q : Plane} (hk : k ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (bumpProduct ψ k p q * contractedPair η d p q * ‖k‖^2 * ‖p‖^2 * ‖q‖^2) *
      (timeWeight η d l k p q t 0 0 - timeWeight η d l k p q 0 t t +
       (timeWeight η d l p k q 0 t 0 - timeWeight η d l p k q t 0 t) +
       (timeWeight η d l q k p 0 t 0 - timeWeight η d l q k p t 0 t)) =
      (l.toReal ^ 4)⁻¹ * (currentWeight η ψ d k p q *
        timeKernel (‖k‖^2/2) ((‖p‖^2+‖q‖^2)/2) t) := by
  let A := ‖k‖^2
  let B := ‖p‖^2
  let C := ‖q‖^2
  have hA : 0 < A := pow_pos (norm_pos_iff.mpr hk) _
  have hB : 0 < B := pow_pos (norm_pos_iff.mpr hp) _
  have hC : 0 < C := pow_pos (norm_pos_iff.mpr hq) _
  have hM : 0 < A + B + C := by positivity
  have hM' : 0 < A/2 + (B/2+C/2) := by positivity
  have hM'' : 0 < A/2 + (C/2+B/2) := by positivity
  unfold timeWeight
  change _ * (_ * pastTripleTime (A/2) (B/2) (C/2) t 0 0 -
      _ * pastTripleTime (A/2) (B/2) (C/2) 0 t t +
      (_ * pastTripleTime (B/2) (A/2) (C/2) 0 t 0 - _ * pastTripleTime (B/2) (A/2) (C/2) t 0 t) +
      (_ * pastTripleTime (C/2) (A/2) (B/2) 0 t 0 - _ * pastTripleTime (C/2) (A/2) (B/2) t 0 t)) = _
  rw [← mul_sub, ← mul_sub, ← mul_sub, pastTripleTime_first_difference ht hM',
    pastTripleTime_other_difference ht hM', pastTripleTime_other_difference ht hM'']
  rw [add_comm (C/2) (B/2), ← add_div, contracted_comm η d k q]
  have hden : A/2+(B+C)/2 = (A+B+C)/2 := by ring
  have hn : (A/2+(B+C)/2) ≠ 0 := by rw [hden]; positivity
  have hcur : currentWeight η ψ d k p q =
      bumpProduct ψ k p q * (2 * A * contractedPair η d p q / (A+B+C)) *
        (B * (contractedPair η d p q - contractedPair η d q k) +
         C * (contractedPair η d p q - contractedPair η d k p)) := rfl
  rw [hcur]
  change (bumpProduct ψ k p q * contractedPair η d p q * A * B * C) * _ =
    (l.toReal ^ 4)⁻¹ * (_ * timeKernel (A/2) ((B+C)/2) t)
  field_simp [hL, hA.ne', hB.ne', hC.ne', hM.ne', hn]
  ring

private theorem currentWeight_zero_modes (η : Mollifier) (ψ : MatrixBump)
    (d : ℝ) (k p q : Plane) (h : k = 0 ∨ p = 0 ∨ q = 0) :
    currentWeight η ψ d k p q = 0 := by
  rcases h with rfl | rfl | rfl <;>
    simp only [currentWeight, contractedPair, inner_zero_left, inner_zero_right,
      neg_zero, zero_mul, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div]

private theorem radialDirectional_combined_sum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (i : Fin 2) (t : ℝ) :
    let f := radialTestNumerator ψ
    let g := directionalTestNumerator η ψ d i
    HasSum (fun u : Mode × Mode =>
      let k := angularFrequency l (-(u.1+u.2))
      let p := angularFrequency l u.1
      let q := angularFrequency l u.2
      if u.1 = 0 ∨ u.2 = 0 ∨ u.1 + u.2 = 0 then 0 else
        testModes η ψ d i k p q *
          ((timeWeight η d l k p q t 0 0 - timeWeight η d l k p q 0 t t +
            (timeWeight η d l p k q 0 t 0 - timeWeight η d l p k q t 0 t) +
            (timeWeight η d l q k p 0 t 0 - timeWeight η d l q k p t 0 t) : ℝ) : ℂ))
     (((∫ ω, correctionPairing η d ξ f t ω *
       (linearPairing η d ξ g 0 ω * linearPairing η d ξ g 0 ω) ∂P) -
       (∫ ω, correctionPairing η d ξ f 0 ω *
         (linearPairing η d ξ g t ω * linearPairing η d ξ g t ω) ∂P) +
       2 * ((∫ ω, correctionPairing η d ξ g 0 ω *
         (linearPairing η d ξ f t ω * linearPairing η d ξ g 0 ω) ∂P) -
       (∫ ω, correctionPairing η d ξ g t ω *
         (linearPairing η d ξ f 0 ω * linearPairing η d ξ g t ω) ∂P)) : ℝ) : ℂ) := by
  have h₀ := (radial_sum η ψ hd hl hlt hξ i t 0 0).sub (radial_sum η ψ hd hl hlt hξ i 0 t t)
  have h₁ := (direction_sum_left η ψ hd hl hlt hξ i 0 t 0).sub
    (direction_sum_left η ψ hd hl hlt hξ i t 0 t)
  have h₂ := (direction_sum_right η ψ hd hl hlt hξ i 0 t 0).sub
    (direction_sum_right η ψ hd hl hlt hξ i t 0 t)
  have h := (h₀.add h₁).add h₂
  dsimp only
  rw [two_mul]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, add_assoc] at h ⊢
  refine h.congr_fun fun u => ?_
  by_cases hu : u.1 = 0 ∨ u.2 = 0 ∨ u.1 + u.2 = 0
  · simp only [ite_eq_left hu, sub_self, add_zero]
  · simp only [ite_eq_right hu]
    ring

public theorem skewCorrectionAt_eq_spectral (η : Mollifier) (ψ : MatrixBump)
    {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {t : ℝ} (ht : 0 ≤ t) :
    skewCorrectionAt η ψ d P ξ t = spectralSkewAt η ψ d l t := by
  have h := (radialDirectional_combined_sum η ψ hd hl hlt hξ 0 t).add
    (radialDirectional_combined_sum η ψ hd hl hlt hξ 1 t)
  let a := fun u : Mode × Mode =>
    let k := angularFrequency l (-(u.1+u.2))
    let p := angularFrequency l u.1
    let q := angularFrequency l u.2
    (l.toReal^4)⁻¹ * (currentWeight η ψ d k p q *
      timeKernel (‖k‖^2/2) ((‖p‖^2+‖q‖^2)/2) t)
  have hl₀ := zero_lt_one.trans_le hl
  have hL : l.toReal ≠ 0 := (ENNReal.toReal_pos hl₀.ne' hlt.ne).ne'
  have hn (m : Mode) (hm : m ≠ 0) : angularFrequency l m ≠ 0 := by
    have := (by positivity : 0 < 2 * Real.pi / l.toReal).trans_le (frequency_norm_lower hl₀ hlt hm)
    exact norm_pos_iff.mp this
  have hs : HasSum (fun u => (a u : ℂ)) (skewCorrectionAt η ψ d P ξ t : ℂ) := by
    rw [skewCorrectionAt, Fin.sum_univ_two, Complex.ofReal_add]
    refine h.congr_fun fun u => ?_
    dsimp only [Pi.add_apply]
    by_cases hu : u.1 = 0 ∨ u.2 = 0 ∨ u.1 + u.2 = 0
    · simp only [ite_eq_left hu, add_zero]
      have hzero : angularFrequency l (-(u.1+u.2)) = 0 ∨
          angularFrequency l u.1 = 0 ∨ angularFrequency l u.2 = 0 := by
        rcases hu with hu | hu | hu
        · exact Or.inr (Or.inl (hu ▸ frequency_zero l))
        · exact Or.inr (Or.inr (hu ▸ frequency_zero l))
        · exact Or.inl (by rw [hu, neg_zero, frequency_zero])
      simp only [a, currentWeight_zero_modes η ψ d _ _ _ hzero, zero_mul, mul_zero, Complex.ofReal_zero]
    · simp only [ite_eq_right hu, ← add_mul]
      have htest := sum_testModes η ψ hd.1 (angularFrequency l (-(u.1+u.2)))
        (angularFrequency l u.1) (angularFrequency l u.2)
      rw [Fin.sum_univ_two] at htest
      rw [htest, ← Complex.ofReal_mul]
      obtain ⟨hp, hq, hk⟩ := not_or.mp hu |>.imp_right not_or.mp
      exact congrArg Complex.ofReal
        (weighted_time_difference η ψ d hL (hn _ (neg_ne_zero.mpr hk)) (hn _ hp) (hn _ hq) ht).symm
  have hr := Complex.reCLM.hasSum hs
  change HasSum a (skewCorrectionAt η ψ d P ξ t) at hr
  rw [← hr.tsum_eq, spectralSkewAt]
  exact tsum_mul_left

end KPZ.Skew
