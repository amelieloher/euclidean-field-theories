module

import KPZ.Proofs.Common.TorusNeighborhoods
import KPZ.Proofs.Common.Covariance
public import KPZ.Statements.Sec10.Defs.Covariance
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Sec09a.LocalTest.TorusPacking
import KPZ.Proofs.Sec08.Resolvent.Weight

/-! # Bounding a frozen covariance by two local approximations

For the disjoint regions of the proof of Lemma 8.12, bound the absolute covariance.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Decay

open Foundations

section Product

variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
  {μ : Measure E} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]

private theorem mul_le_weighted_squares (a b : ℝ) {k : ℝ} (hk : 0 < k) :
    |2 * a * b| ≤ k * a ^ 2 + k⁻¹ * b ^ 2 := by
  have he : (k * a ^ 2 + k⁻¹ * b ^ 2) * k = (k * a) ^ 2 + b ^ 2 := by
    field_simp
  apply abs_le.mpr
  constructor
  · apply (le_of_mul_le_mul_right ?_ hk)
    rw [neg_mul, he]
    nlinarith only [sq_nonneg (k * a + b)]
  · apply (le_of_mul_le_mul_right ?_ hk)
    rw [he]
    nlinarith only [sq_nonneg (k * a - b)]

private theorem frozenCov_le {X Y : E × Ω → ℝ} (hX : MemLp X 2 (μ.prod P))
    (hY : MemLp Y 2 (μ.prod P)) {k : ℝ} (hk : 0 < k) :
    |meanFiberCovariance μ P X Y| ≤ k * (∫ q, X q ^ 2 ∂(μ.prod P)) +
      k⁻¹ * (∫ q, Y q ^ 2 ∂(μ.prod P)) := by
  let Q := μ.prod (P.prod P)
  let D (X : E × Ω → ℝ) (q : E × (Ω × Ω)) := X (q.1, q.2.1) - X (q.1, q.2.2)
  have hp₁ := (MeasurePreserving.id μ).prod (measurePreserving_fst (μ := P) (ν := P))
  have hp₂ := (MeasurePreserving.id μ).prod (measurePreserving_snd (μ := P) (ν := P))
  have hD (X : E × Ω → ℝ) (hx : MemLp X 2 (μ.prod P)) : MemLp (D X) 2 Q :=
    (hx.comp_measurePreserving hp₁).sub (hx.comp_measurePreserving hp₂)
  have hiX := (memLp_two_iff_integrable_sq (hD X hX).aestronglyMeasurable).1 (hD X hX)
  have hiY := (memLp_two_iff_integrable_sq (hD Y hY).aestronglyMeasurable).1 (hD Y hY)
  have hi : Integrable (fun q => 2 * D X q * D Y q) Q := by
    simp_rw [mul_assoc]
    exact ((hD X hX).integrable_mul (hD Y hY)).const_mul 2
  have h := abs_integral_le_integral_abs.trans
    (integral_mono hi.abs ((hiX.const_mul k).add (hiY.const_mul k⁻¹))
      (fun q => mul_le_weighted_squares (D X q) (D Y q) hk))
  change |∫ q, 2 * D X q * D Y q ∂Q| ≤
    ∫ q, k * D X q ^ 2 + k⁻¹ * D Y q ^ 2 ∂Q at h
  rw [show (fun q => 2 * D X q * D Y q) = (fun q => 2 * (D X q * D Y q)) by
    funext; ring, integral_const_mul, integral_add (hiX.const_mul k) (hiY.const_mul k⁻¹),
    integral_const_mul, integral_const_mul] at h
  have he := (KPZ.frozen_covariance_pair hX hY).2
  change (∫ q, D X q * D Y q ∂Q) = 2 * meanFiberCovariance μ P X Y at he
  rw [he, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have h₁ := mul_le_mul_of_nonneg_left (KPZ.integral_sq_two_copies_le hX) hk.le
  have h₂ := mul_le_mul_of_nonneg_left (KPZ.integral_sq_two_copies_le hY) (inv_nonneg.mpr hk.le)
  linarith only [h, h₁, h₂]

end Product

private theorem covariance_region_zero {E Ω : Type} [MeasurableSpace E] [mΩ : MeasurableSpace Ω]
    {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E}
    [IsProbabilityMeasure μ] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {S T : Set (ℝ × Plane)} (hST : Disjoint S T)
    {F G : E × Ω → ℝ} (hF : Measurable[(inferInstance : MeasurableSpace E).prod (noiseSigma ξ S)] F)
    (hG : Measurable[(inferInstance : MeasurableSpace E).prod (noiseSigma ξ T)] G)
    (hf : MemLp F 2 (μ.prod P)) (hg : MemLp G 2 (μ.prod P)) :
    meanFiberCovariance μ P F G = 0 := by
  let regions : Bool → Set (ℝ × Plane) := fun b => cond b T S
  have hr : Pairwise (fun i j => spaceTimeMeasure l (regions i ∩ regions j) = 0) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · simp [regions, Set.disjoint_iff_inter_eq_empty.mp hST]
    · simp [regions, Set.disjoint_iff_inter_eq_empty.mp hST.symm]
    · exact (hij rfl).elim
  have hind : Indep (noiseSigma ξ S) (noiseSigma ξ T) P :=
    (noiseIndependence l Ω P ξ hξ regions hr).indep (i := false) (j := true) (by decide)
  unfold meanFiberCovariance
  rw [← integral_zero (μ := μ) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [KPZ.memLp_two_fiber hf, KPZ.memLp_two_fiber hg] with h hf' hg'
  have hfσ : Measurable[noiseSigma ξ S] (fun ω => F (h, ω)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hgσ : Measurable[noiseSigma ξ T] (fun ω => G (h, ω)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  have hp := indep_of_indep_of_le_left
    (indep_of_indep_of_le_right hind hgσ.comap_le) hfσ.comap_le
  exact ((IndepFun_iff_Indep _ _ _).2 hp).covariance_eq_zero hf' hg'

private theorem covariance_centered {η : Mollifier} {l : ℝ≥0∞} {d v t b m : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} [IsProbabilityMeasure μ]
    (x y : Plane)
    (hVx : MemLp (fun q : Height × Ω => smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x) 2 (μ.prod P))
    (hVy : MemLp (fun q : Height × Ω => smoothedHeight b (flow η d v ξ 0 t q.1 q.2) y) 2 (μ.prod P)) :
    let W (z : Plane) (q : Height × Ω) :=
      smoothedHeight b (flow η d v ξ 0 t q.1 q.2) z - smoothedHeight 1 q.1 z - m
    stationaryMeanCovariance η d v μ P ξ t b x y = meanFiberCovariance μ P (W x) (W y) := by
  intro W
  apply integral_congr_ae
  filter_upwards [KPZ.memLp_two_fiber hVx, KPZ.memLp_two_fiber hVy] with h hx hy
  simp only [W, sub_sub]
  rw [covariance_sub_const_left (hx.integrable (by norm_num)),
    covariance_sub_const_right (hy.integrable (by norm_num))]

public theorem covariance_upper_by_approximation {η : Mollifier} {l : ℝ≥0∞} {d v t b m : ℝ}
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} [IsProbabilityMeasure μ]
    (hξ : IsWhiteNoise l ξ P) {z : Plane} {ρ : ℝ}
    (hsep : 2 * (ρ + d / 8) < torusNorm l z)
    (hV : ∀ x, MemLp (fun q : Height × Ω => smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x)
      2 (μ.prod P))
    {A B R δ : ℝ} (hA : 0 < A) (_hB : 0 ≤ B) (hR : 0 ≤ R) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let W (x : Plane) (q : Height × Ω) :=
      smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x - smoothedHeight 1 q.1 x - m
    let S (x : Plane) := {p : ℝ × Plane | p.1 ∈ Icc 0 t ∧ torusNorm l (p.2 - x) ≤ ρ + d / 8}
    (∀ x, MemLp (W x) 2 (μ.prod P) ∧ (∫ q, W x q ^ 2 ∂(μ.prod P)) ≤ B * A ^ 2) →
    (∀ x, ∃ f : Height × Ω → ℝ, Measurable[(inferInstance : MeasurableSpace Height).prod
      (noiseSigma ξ (S x))] f ∧ MemLp f 2 (μ.prod P) ∧
      (∫ q, (W x q - f q) ^ 2 ∂(μ.prod P)) ≤ R * A ^ 2 * δ ^ 2) →
    |stationaryMeanCovariance η d v μ P ξ t b 0 z| ≤ (3 * B + 4 * R) * A ^ 2 * δ := by
  intro W S hW hloc
  obtain ⟨F, hF, hf, heF⟩ := hloc 0
  obtain ⟨G, hG, hg, heG⟩ := hloc z
  have hz := covariance_region_zero hξ (KPZ.disjoint_torus_neighborhoods (t := t) hsep) hF hG hf hg
  have hX := (hW 0).1
  have hY := (hW z).1
  have h₁ := frozenCov_le (hX.sub hf) hY (inv_pos.mpr hδ)
  have h₂ := frozenCov_le hf (hY.sub hg) hδ
  rw [inv_inv] at h₁
  change |meanFiberCovariance μ P (W 0 - F) (W z)| ≤ δ⁻¹ * (∫ q, (W 0 q - F q) ^ 2 ∂(μ.prod P)) +
    δ * (∫ q, W z q ^ 2 ∂(μ.prod P)) at h₁
  change |meanFiberCovariance μ P F (W z - G)| ≤ δ * (∫ q, F q ^ 2 ∂(μ.prod P)) +
    δ⁻¹ * (∫ q, (W z q - G q) ^ 2 ∂(μ.prod P)) at h₂
  have hF2 : (∫ q, F q ^ 2 ∂(μ.prod P)) ≤ 2 * (B + R) * A ^ 2 := by
    have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
    have hxi := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).1 hX
    have hdi : Integrable (fun q => (W 0 q - F q) ^ 2) (μ.prod P) :=
      (memLp_two_iff_integrable_sq (hX.sub hf).aestronglyMeasurable).1 (hX.sub hf)
    calc
      _ ≤ ∫ q, 2 * W 0 q ^ 2 + 2 * (W 0 q - F q) ^ 2 ∂(μ.prod P) :=
        integral_mono hi ((hxi.const_mul _).add (hdi.const_mul _)) fun q => by
          dsimp only
          nlinarith only [sq_nonneg (2 * W 0 q - F q)]
      _ ≤ _ := by
        rw [integral_add (hxi.const_mul _) (hdi.const_mul _), integral_const_mul, integral_const_mul]
        have hδ₂ := pow_le_pow_left₀ hδ.le hδ₁ 2
        have hE := heF.trans (mul_le_mul_of_nonneg_left hδ₂ (by positivity : 0 ≤ R * A ^ 2))
        nlinarith only [(hW 0).2, hE]
  have herror : δ⁻¹ * (R * A ^ 2 * δ ^ 2) = R * A ^ 2 * δ := by
    field_simp
  rw [covariance_centered 0 z (hV 0) (hV z), meanFiberCovariance_sub_add hX hY hf hg, hz, add_zero]
  have h₁' := h₁.trans (add_le_add (mul_le_mul_of_nonneg_left heF (inv_nonneg.mpr hδ.le))
    (mul_le_mul_of_nonneg_left (hW z).2 hδ.le))
  have h₂' := h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hF2 hδ.le)
    (mul_le_mul_of_nonneg_left heG (inv_nonneg.mpr hδ.le)))
  rw [herror] at h₁' h₂'
  exact (abs_add_le ..).trans ((add_le_add h₁' h₂').trans_eq (by ring))

public theorem covariance_crude_upper {η : Mollifier} {l : ℝ≥0∞} {d v t b m : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} [IsProbabilityMeasure μ]
    (z : Plane) (D : ℝ)
    (hV : ∀ x, MemLp (fun q : Height × Ω => smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x)
      2 (μ.prod P)) :
    let W (x : Plane) (q : Height × Ω) :=
      smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x - smoothedHeight 1 q.1 x - m
    (∀ x, MemLp (W x) 2 (μ.prod P) ∧ (∫ q, W x q ^ 2 ∂(μ.prod P)) ≤ D) →
    |stationaryMeanCovariance η d v μ P ξ t b 0 z| ≤ 2 * D := by
  intro W hW
  rw [covariance_centered 0 z (hV 0) (hV z)]
  have h := frozenCov_le (hW 0).1 (hW z).1 (k := 1) one_pos
  simp only [inv_one, one_mul] at h
  exact h.trans ((add_le_add (hW 0).2 (hW z).2).trans_eq (by ring))

end KPZ.Decay
