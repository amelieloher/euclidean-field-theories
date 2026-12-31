module

public import KPZ.Proofs.Sec05.Gauss.WeightedMoments
import Mathlib.Analysis.MeanInequalities

/-!
Uniform Gaussian moments of the two reciprocal-distance weights. One can
integrate a free endpoint even for two pairs sharing a position.
-/

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal

namespace KPZ

private theorem gauss_cutoff_rpow_moment {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z => gaussContactCutoff ε z ^ (3 / 2 : ℝ)) ∧
      (∫ z, gaussContactCutoff ε z ^ (3 / 2 : ℝ)) ≤
        ∫ z, gaussContactInv z ^ (3 / 2 : ℝ) := by
  have h₀ (z : Plane) := gauss_contactCutoff_nonneg hε z
  have hm := (((gauss_contactCutoff_smooth hε).continuous.measurable).pow_const (3 / 2 : ℝ))
  have hb : ∀ᵐ z : Plane ∂volume,
      gaussContactCutoff ε z ^ (3 / 2 : ℝ) ≤ gaussContactInv z ^ (3 / 2 : ℝ) := by
    filter_upwards [Measure.ae_ne (volume : Measure Plane) 0] with z hz
    refine Real.rpow_le_rpow (h₀ z) ?_ (by norm_num)
    by_cases h : ‖z‖ < 3 / 4
    · have hpos := norm_pos_iff.mpr hz
      have hR : ‖z‖ ≤ gaussContactRadius ε z :=
        (Real.sqrt_sq (norm_nonneg z)).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      have H : z ∈ Metric.ball 0 (3 / 4) := by
        simpa only [Metric.mem_ball, dist_zero_right] using h
      rw [gaussContactInv, Set.indicator_of_mem H, gaussContactCutoff]
      rw [← one_div]
      exact (div_le_div_of_nonneg_right gaussContactBump.le_one
        (hpos.le.trans hR)).trans (one_div_le_one_div_of_le hpos hR)
    · rw [gauss_contactCutoff_zero ε (le_of_not_gt h)]
      exact gauss_contactInv_nonneg _
  have hi := gauss_contactInv_rpow_integrable.mono' hm.aestronglyMeasurable
    (hb.mono fun z hz => by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (h₀ _) _)])
  exact ⟨hi, integral_mono_ae hi gauss_contactInv_rpow_integrable hb⟩

private theorem gauss_rpow_sum_integral {X I : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Finset I) (F : I → X → ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hF : ∀ i ∈ S, Measurable (F i)) (h₀ : ∀ i ∈ S, ∀ x, 0 ≤ F i x)
    (hI : ∀ i ∈ S, Integrable (fun x => F i x ^ p) μ) {K : ℝ}
    (hK : ∀ i ∈ S, (∫ x, F i x ^ p ∂μ) ≤ K) :
    Integrable (fun x => (∑ i ∈ S, F i x) ^ p) μ ∧
      (∫ x, (∑ i ∈ S, F i x) ^ p ∂μ) ≤ (S.card : ℝ) ^ p * K := by
  let C := (S.card : ℝ) ^ (p - 1)
  have hc : 0 ≤ C := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb (x : X) : (∑ i ∈ S, F i x) ^ p ≤ C * ∑ i ∈ S, F i x ^ p :=
    Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S (f := fun i => F i x) hp (fun i hi => h₀ i hi x)
  have hm : Measurable (fun x => (∑ i ∈ S, F i x) ^ p) :=
    (Finset.measurable_sum S hF).pow_const _
  have hj : Integrable (fun x => C * ∑ i ∈ S, F i x ^ p) μ :=
    (integrable_finsetSum _ hI).const_mul C
  have hi := hj.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun i hi => h₀ i hi x) _)]
    exact hb x)
  refine ⟨hi, (integral_mono hi hj hb).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ hI]
  by_cases hS : S = ∅
  · subst S
    simp [C, Real.zero_rpow (show p ≠ 0 by linarith)]
  have he : C * (S.card : ℝ) = (S.card : ℝ) ^ p := by
    change (S.card : ℝ) ^ (p - 1) * (S.card : ℝ) = _
    have hcard : (0 : ℝ) < S.card := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    rw [← Real.rpow_add_one hcard.ne', sub_add_cancel]
  rw [← he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (g := fun _ => K) hK

/-- Uniform power-three-halves bounds for the sum of single contacts and the
sum of all products of distinct contacts. -/
public theorem gauss_contact_moments (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l → 2 ≤ l.toReal → ∀ {ε : ℝ}, 0 < ε →
      ∀ c : GaussPair n → Plane,
      let μ := stdGaussian (GaussianConfigSpace n)
      let t (x : GaussianConfigSpace n) := ∑ e : GaussPair n, gaussPairWeight l ε c e x
      ∀ W ∈ ({t, gaussMixedWeight l ε c} : Set (GaussianConfigSpace n → ℝ)),
        Integrable (fun x => W x ^ (3 / 2 : ℝ)) μ ∧ (∫ x, W x ^ (3 / 2 : ℝ) ∂μ) ≤ C := by
  classical
  obtain ⟨B, hB, hmoment⟩ := gauss_real_pair_moment
  let p : ℝ := 3 / 2
  have hp : 0 < p := by norm_num [p]
  have hp₁ : 1 ≤ p := by norm_num [p]
  let K := B * ∫ z, gaussContactInv z ^ p
  have hK : 0 ≤ K := mul_nonneg hB (integral_nonneg fun z =>
    Real.rpow_nonneg (gauss_contactInv_nonneg z) _)
  let S := (Finset.univ : Finset (GaussPair n))
  let C := (S.card : ℝ) ^ p * K + (S.offDiag.card : ℝ) ^ p * K ^ 2
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hK)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
  refine ⟨C, hC, ?_⟩
  intro l hl₀ hl ε hε c
  dsimp only
  intro W hW
  let μ := stdGaussian (GaussianConfigSpace n)
  let T := gaussPairWeight l ε c
  let F := gaussContactCutoff ε
  have hF := (gauss_contactCutoff_smooth hε).continuous.measurable
  have hF₀ := gauss_contactCutoff_nonneg hε
  have hFs (z : Plane) (hz : 3 / 4 ≤ ‖z‖) : F z = 0 := gauss_contactCutoff_zero ε hz
  obtain ⟨hi, hb⟩ := gauss_cutoff_rpow_moment hε
  have hT (e : GaussPair n) : Continuous (T e) :=
    (gauss_periodicContactWeight_smooth hl hε).continuous.comp
      ((gaussPairDisplacement e.1.1 e.1.2).continuous.sub continuous_const)
  have hT₀ (e : GaussPair n) (x : GaussianConfigSpace n) : 0 ≤ T e x :=
    gauss_periodicContactWeight_nonneg l hε _
  have hs (e : GaussPair n) :
      Integrable (fun x => T e x ^ p) μ ∧ (∫ x, T e x ^ p ∂μ) ≤ K := by
    obtain ⟨hm, hk⟩ := hmoment hl₀ hl e (c e) e.1.1 (Or.inl rfl) hF hF₀ hFs hp hi
      (A := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ _ => rfl)
      (integrable_const 1)
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at hm hk
    exact ⟨hm, hk.trans (mul_le_mul_of_nonneg_left hb hB)⟩
  have hm (e f : GaussPair n) (hef : e ≠ f) :
      Integrable (fun x => (T e x * T f x) ^ p) μ ∧
        (∫ x, (T e x * T f x) ^ p ∂μ) ≤ K ^ 2 := by
    obtain ⟨k, hk, hk₁, hk₂⟩ := gauss_pair_free_endpoint hef
    have hAe (X : Fin n → Plane) (y : Plane) :
        T e (toLp 2 (Function.update X k y)) ^ p = T e (toLp 2 X) ^ p := by
      simp only [T, gaussPairWeight, gaussPairDisplacement_apply,
        Function.update_of_ne (Ne.symm hk₁), Function.update_of_ne (Ne.symm hk₂)]
    obtain ⟨hI, hB'⟩ := hmoment hl₀ hl f (c f) k hk hF hF₀ hFs hp hi
      ((hT e).measurable.pow_const p) (fun x => Real.rpow_nonneg (hT₀ e x) _)
      hAe (hs e).1
    have he (x : GaussianConfigSpace n) : (T e x * T f x) ^ p = T e x ^ p * T f x ^ p :=
      Real.mul_rpow (hT₀ e x) (hT₀ f x)
    simp_rw [he]
    refine ⟨hI, hB'.trans ?_⟩
    rw [sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb hB) (hs e).2
      (integral_nonneg fun x => Real.rpow_nonneg (hT₀ e x) _) hK
  change W = (fun x => ∑ e : GaussPair n, T e x) ∨ W = gaussMixedWeight l ε c at hW
  rcases hW with rfl | rfl
  · obtain ⟨hI, hB'⟩ := gauss_rpow_sum_integral S T hp₁ (fun e _ => (hT e).measurable)
      (fun e _ => hT₀ e) (fun e _ => (hs e).1) (fun e _ => (hs e).2)
    exact ⟨hI, hB'.trans (le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)))⟩
  · let Q (ef : GaussPair n × GaussPair n) (x : GaussianConfigSpace n) := T ef.1 x * T ef.2 x
    have H (ef : GaussPair n × GaussPair n) (he : ef ∈ S.offDiag) :=
      hm ef.1 ef.2 (Finset.mem_offDiag.mp he).2.2
    obtain ⟨hI, hB'⟩ := gauss_rpow_sum_integral S.offDiag Q hp₁
      (fun ef _ => ((hT ef.1).mul (hT ef.2)).measurable)
      (fun ef _ x => mul_nonneg (hT₀ ef.1 x) (hT₀ ef.2 x))
      (fun ef hf => (H ef hf).1) (fun ef hf => (H ef hf).2)
    exact ⟨hI, hB'.trans (le_add_of_nonneg_left
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hK))⟩

end KPZ
