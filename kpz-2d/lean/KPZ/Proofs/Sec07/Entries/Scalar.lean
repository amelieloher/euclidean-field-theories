module

public import KPZ.Statements.Sec06.ObservationExpansion
import KPZ.Proofs.Foundations.TorusMeasures.MeasurableIntegral
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Sec06.OneStep.Polynomial
import KPZ.Proofs.Sec06.OneStep.Adjoint

/-! Testing signed observation coefficients and dividing the resulting scalar series. -/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.MatrixEntryProof

private theorem variation_one {n : ℕ} (ν : SignedMeasure (Fin n → Plane)) :
    weightedVariation 1 ν = ν.variation univ := by
  simp [weightedVariation, SignedMeasure.totalVariation_eq_variation]

private theorem mul_norm_le : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    simp only [ContinuousLinearMap.mul_apply', norm_mul]
    ring_nf
    exact le_rfl

private theorem test_bound {n : ℕ} (ν : SignedMeasure (Fin n → Plane))
    (f : (Fin n → Plane) → ℝ) {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hf : ∀ X, |f X| ≤ M) (hν : weightedVariation 1 ν ≤ ENNReal.ofReal D) :
    |integrateSigned ν f| ≤ M * D := by
  have : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hmass : ν.variation.real univ ≤ D := by
    rw [variation_one] at hν
    simpa only [Measure.real, ENNReal.toReal_ofReal hD] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hν
  rw [← Real.norm_eq_abs]
  exact (VectorMeasure.norm_integral_le_of_norm_le_const
      (B := ContinuousLinearMap.mul ℝ ℝ) (μ := ν)
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hf x)).trans
    (calc
      _ ≤ (M * 1) * D :=
        mul_le_mul (mul_le_mul_of_nonneg_left mul_norm_le hM) hmass ENNReal.toReal_nonneg
          (mul_nonneg hM zero_le_one)
      _ = M * D := by rw [mul_one])

private theorem test_polynomial_shift (k s : ℕ) (u : ℝ) (A : ℕ → ℝ)
    (hzero : ∀ j < s, A j = 0) :
    expansionPolynomial (k + s) u A = u ^ s * expansionPolynomial k u (fun j => A (j + s)) := by
  simp only [expansionPolynomial, smul_eq_mul]
  rw [show k + s + 1 = s + (k + 1) by omega, Finset.sum_range_add, Finset.mul_sum]
  have hz : (∑ j ∈ Finset.range s, u ^ j * A j) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hzero j (Finset.mem_range.mp hj), mul_zero]
  rw [hz, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [show s + j = j + s by omega, pow_add]
  ring

private theorem divide_remainder (k s : ℕ) {C u X : ℝ} (hu : 0 < u) {A : ℕ → ℝ}
    (hzero : ∀ j < s, A j = 0)
    (h : |X - expansionPolynomial (k + s) u A| ≤ C * u ^ (k + s + 1)) :
    |X / u ^ s - expansionPolynomial k u (fun j => A (j + s))| ≤ C * u ^ (k + 1) := by
  have hp := pow_pos hu s
  have he : X / u ^ s - expansionPolynomial k u (fun j => A (j + s)) =
      (X - u ^ s * expansionPolynomial k u (fun j => A (j + s))) / u ^ s := by
    field_simp [hp.ne']
  rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  rw [test_polynomial_shift k s u A hzero] at h
  rw [show k + s + 1 = (k + 1) + s by omega, pow_add u (k + 1) s, ← mul_assoc] at h
  exact h

private theorem weighted_mass_of_gaussian {n : ℕ} (ν : SignedMeasure (Fin n → Plane))
    (l : ℝ≥0∞) {C : ℝ} (hC : 0 < C)
    (h : (∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i : Fin n, torusNorm l (X i)) ^ 2 / C))
      ∂ν.totalVariation) ≤ ENNReal.ofReal C) :
    weightedVariation 1 ν ≤ ENNReal.ofReal C := by
  refine (lintegral_mono fun X => ?_).trans h
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))

private theorem gaussian_test_bound {n : ℕ} (ν : SignedMeasure (Fin n → Plane))
    (f : (Fin n → Plane) → ℝ) {D C : ℝ} (hD : 0 ≤ D) (hC : 0 < C)
    (hf : ∀ X, |f X| ≤ D * (1 + ⨆ i : Fin n, torusNorm ⊤ (X i)))
    (hν : (∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i : Fin n, torusNorm ⊤ (X i)) ^ 2 / C))
      ∂ν.totalVariation) ≤ ENNReal.ofReal C) :
    |integrateSigned ν f| ≤ D * (2 + C) * C := by
  let W := fun X : Fin n → Plane =>
    ENNReal.ofReal (Real.exp ((⨆ i : Fin n, torusNorm ⊤ (X i)) ^ 2 / C))
  have hs : ∀ r : ℝ, 1 + r ≤ (2 + C) * Real.exp (r ^ 2 / C) := by
    intro r
    have h₁ := Real.one_le_exp (show 0 ≤ r ^ 2 / C by positivity)
    have h₂ := (le_add_of_nonneg_right zero_le_one : r ^ 2 / C ≤ r ^ 2 / C + 1).trans
      (Real.add_one_le_exp _)
    have h₃ := mul_le_mul_of_nonneg_left h₂ hC.le
    rw [mul_div_cancel₀ _ hC.ne'] at h₃
    nlinarith only [h₁, h₃, sq_nonneg (r - 1 / 2)]
  have he : (∫⁻ X, ENNReal.ofReal ‖f X‖ ∂ν.variation) ≤
      ENNReal.ofReal (D * (2 + C) * C) := by
    rw [← SignedMeasure.totalVariation_eq_variation, ENNReal.ofReal_mul (show 0 ≤ D * (2 + C) by positivity)]
    calc
      _ ≤ ∫⁻ X, ENNReal.ofReal (D * (2 + C)) * W X ∂ν.totalVariation := by
        apply lintegral_mono
        intro X
        change ENNReal.ofReal ‖f X‖ ≤ ENNReal.ofReal (D * (2 + C)) * W X
        dsimp only [W]
        rw [Real.norm_eq_abs, ← ENNReal.ofReal_mul (show 0 ≤ D * (2 + C) by positivity)]
        exact ENNReal.ofReal_le_ofReal ((hf X).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hs _) hD))
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
  rw [← Real.norm_eq_abs]
  refine (VectorMeasure.norm_integral_le_lintegral_norm (B := ContinuousLinearMap.mul ℝ ℝ)).trans ?_
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (show 0 ≤ D * (2 + C) * C by positivity)] at hreal
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg mul_norm_le |>.trans hreal

private theorem integrate_difference {n : ℕ} (ν : SignedMeasure (Fin n → Plane))
    {f g : (Fin n → Plane) → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ} (hM : ∀ X, |f X| ≤ M) (hN : ∀ X, |g X| ≤ N) :
    integrateSigned ν (fun X => f X - g X) = integrateSigned ν f - integrateSigned ν g :=
  VectorMeasure.integral_sub (OneStep.signedIntegrable_bdd ν hf hM)
    (OneStep.signedIntegrable_bdd ν hg hN)

private theorem test_map {n : ℕ} {l : ℝ≥0∞} (ν : SignedMeasure (Fin n → Plane))
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hp : IsPeriodicTest l f)
    (hb : ∀ X, |f X| ≤ 1) :
    integrateSigned (ν.map (projectPositions l)) f = integrateSigned ν f := by
  have he := Foundations.periodic_comp_torusPositionProjection hp
  unfold integrateSigned
  rw [VectorMeasure.integral_map (Foundations.torusPositionProjection_measurable l n)
    hf.aestronglyMeasurable (by
      rw [he]
      exact OneStep.signedIntegrable_bdd ν hf hb)]
  change integrateSigned ν (f ∘ projectPositions l) = integrateSigned ν f
  rw [he]

private theorem product_data {n : ℕ} {l : ℝ≥0∞} (f : Fin n → Plane → ℝ)
    (hf : ∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ 1) :
    Measurable (fun X : Fin n → Plane => ∏ i, f i (X i)) ∧
    IsPeriodicTest l (fun X : Fin n → Plane => ∏ i, f i (X i)) ∧
    ∀ X : Fin n → Plane, |∏ i, f i (X i)| ≤ 1 := by
  refine ⟨Finset.measurable_prod _ fun i _ => (hf i).1.comp (measurable_pi_apply i), ?_, ?_⟩
  · intro β hβ X
    exact Finset.prod_congr rfl fun i _ => (hf i).2.1 (β i) (hβ i) (X i)
  · intro X
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => (hf i).2.2 (X i)

/-- Integrate a pointwise uniform error against a probability law. -/
private theorem average_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} {M : ℝ} (h : ∀ᵐ x ∂μ, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := f)
      (by simpa only [Real.norm_eq_abs] using h))

/-- A setwise measurable signed family gives integrable coefficients under a supported
time law when the total variation bounds hold on that support. -/
private theorem average_integrable {n : ℕ} (m : Measure ℝ) [IsProbabilityMeasure m]
    (ν : ℝ → SignedMeasure (Fin n → Plane))
    (hm : ∀ S, MeasurableSet S → Measurable fun T => ν T S)
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hb : ∀ X, |f X| ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ T ∂m, weightedVariation 1 (ν T) ≤ ENNReal.ofReal C) :
    Integrable (fun T => integrateSigned (ν T) f) m := by
  have hmeas := Foundations.measurablePositionMeasureIntegral ℝ n ν hm
    (fun z => f z.2) (hf.comp measurable_snd) ⟨1, fun z => hb z.2⟩
  refine (integrable_const C).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [h] with T hT
  simpa only [Real.norm_eq_abs, one_mul] using test_bound (ν T) f zero_le_one hC hb hT

/-- Test the observation expansion on a product and integrate over the time law.
The test family and its planar limit are specified before the random inputs. -/
theorem averaged_observation (h : ObservationExpansion.Stmt) (η : Mollifier)
    (k s n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ u₀ θ C : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 < C ∧
    ∀ a : ObservationShape, a.size ≤ n → 2 * s ≤ a.positions + 1 →
    ∀ (m : Measure ℝ) [IsProbabilityMeasure m], (∀ᵐ T ∂m, T ∈ Icc (0 : ℝ) 1) →
    ∀ (f : ℝ → ℝ≥0∞ → Fin a.positions → Plane → ℝ)
      (g : (Fin a.positions → Plane) → ℝ),
      Measurable g → (∀ X, |g X| ≤ 1) →
      (∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        (∀ i, Measurable (f d l i) ∧ IsPeriodic l (f d l i) ∧ ∀ x, |f d l i x| ≤ 1) ∧
        (∀ T ∈ Icc (0 : ℝ) 1, ∀ i, ∫ x, f d l i x ∂observationFreeLaw T (a.group i) = 0) ∧
        ∀ X, |(∏ i, f d l i (X i)) - g X| ≤ M * (d + l.toReal⁻¹) * (1 + ⨆ i : Fin a.positions, torusNorm ⊤ (X i))) →
      ∃ (A : ℝ → ℝ≥0∞ → ℕ → ℝ) (B : ℕ → ℝ),
        (∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
          ExpansionCoefficients (fun x : ℝ => ‖x‖ₑ) k C θ d l.toReal (A d l) B) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
          1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
          ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
          let u := referenceCoupling η d v
          let G := fun T => ∫ z, observationSampleIntegral η d v ξ T a
            (fun X => ∏ i, f d l i (X i)) z ∂observationInputLaw μ P
          AEStronglyMeasurable G m →
          ExpansionError (fun x : ℝ => ‖x‖ₑ) k C u ((∫ T, G T ∂m) / u ^ s) (A d l) := by
  obtain ⟨u₀, θ₀, C₀, hu₀, hθ₀, hC₀, hex⟩ := h η (k + s) n
  let θ := min θ₀ 1
  let C := (1 + M * (2 + C₀)) * C₀
  have hC : C₀ ≤ C := le_mul_of_one_le_left hC₀.le
    (le_add_of_nonneg_right (mul_nonneg hM (by positivity)))
  refine ⟨u₀, θ, C, hu₀, lt_min hθ₀ zero_lt_one, hC₀.trans_le hC, ?_⟩
  intro a ha hs m _ hm f g hg hgb hfg
  obtain ⟨A, B, hmeas, hgauss, hcoef, herror⟩ := hex a ha
  let F (d : ℝ) (l : ℝ≥0∞) (X : Fin a.positions → Plane) := ∏ i, f d l i (X i)
  let c (d : ℝ) (l : ℝ≥0∞) (T : ℝ) (j : ℕ) := integrateSigned (A d l T j) (F d l)
  let b (T : ℝ) (j : ℕ) := integrateSigned (B T j) g
  have massB {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) {j : ℕ} (hj : j ≤ k + s) :
      weightedVariation 1 (B T j) ≤ ENNReal.ofReal C₀ := by
    have hh := (hgauss T hT ⊤ le_top 1 one_pos le_rfl).1 j hj
    rw [ite_eq_left rfl] at hh
    exact weighted_mass_of_gaussian _ _ hC₀ hh
  have massA {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l)
      (hlt : l < ⊤) {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) {j : ℕ} (hj : j ≤ k + s) :
      weightedVariation 1 (A d l T j) ≤ ENNReal.ofReal C₀ :=
    ((hcoef T hT d hd.1 hd.2 l hl hlt).2 j hj).1
  refine ⟨fun d l j => ∫ T, c d l T (j + s) ∂m, fun j => ∫ T, b T (j + s) ∂m, ?_, ?_⟩
  · intro d hd l hl hlt j hj
    have hjs : j + s ≤ k + s := Nat.add_le_add_right hj s
    obtain ⟨hf, hp, hb⟩ := product_data (f d l) (hfg d hd l hl hlt).1
    have hAint := average_integrable m (fun T => A d l T (j + s))
      (fun S hS => ((hmeas _ hjs S hS).2 d l)) hf hb hC₀.le
      (hm.mono fun _ hT => massA hd hl hlt hT hjs)
    have hBint := average_integrable m (fun T => B T (j + s))
      (fun S hS => (hmeas _ hjs S hS).1) hg hgb hC₀.le
      (hm.mono fun _ hT => massB hT hjs)
    simp only [Real.enorm_eq_ofReal_abs]
    constructor
    · exact ENNReal.ofReal_le_ofReal ((average_bound m (hm.mono fun T hT => by
        simpa only [one_mul] using test_bound (A d l T (j + s)) (F d l) zero_le_one hC₀.le hb
          (massA hd hl hlt hT hjs))).trans hC)
    · rw [← integral_sub hAint hBint]
      apply ENNReal.ofReal_le_ofReal
      apply average_bound m
      filter_upwards [hm] with T hT
      have hL : 1 ≤ l.toReal := by simpa using ENNReal.toReal_mono hlt.ne hl
      have hδ : d ^ θ₀ + l.toReal ^ (-θ₀) ≤ d ^ θ + l.toReal ^ (-θ) :=
        add_le_add (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (min_le_left _ _))
          (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _)))
      have hδ' : d + l.toReal⁻¹ ≤ d ^ θ + l.toReal ^ (-θ) := by
        conv_lhs => rw [← Real.rpow_one d, ← Real.rpow_neg_one]
        exact add_le_add (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (min_le_right _ _))
          (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _)))
      let ν := (B T (j + s)).map (projectPositions l)
      have hfirst := test_bound (A d l T (j + s) - ν) (F d l) zero_le_one
        (show 0 ≤ C₀ * (d ^ θ₀ + l.toReal ^ (-θ₀)) by
          exact mul_nonneg hC₀.le (add_nonneg (Real.rpow_nonneg hd.1.le _)
            (Real.rpow_nonneg ENNReal.toReal_nonneg _))) hb
        ((hcoef T hT d hd.1 hd.2 l hl hlt).2 _ hjs).2
      unfold integrateSigned at hfirst
      rw [VectorMeasure.integral_sub_vectorMeasure
        (OneStep.signedIntegrable_bdd _ hf hb) (OneStep.signedIntegrable_bdd _ hf hb)] at hfirst
      change |c d l T (j + s) - integrateSigned ν (F d l)| ≤ _ at hfirst
      rw [test_map _ hf hp hb, one_mul] at hfirst
      have hmoment := (hgauss T hT ⊤ le_top 1 one_pos le_rfl).1 _ hjs
      rw [ite_eq_left rfl] at hmoment
      have hsecond := gaussian_test_bound (B T (j + s)) (fun X => F d l X - g X)
        (mul_nonneg hM (add_nonneg hd.1.le (inv_nonneg.mpr ENNReal.toReal_nonneg))) hC₀
        (hfg d hd l hl hlt).2.2 hmoment
      rw [integrate_difference _ hf hg hb hgb] at hsecond
      change |c d l T (j + s) - b T (j + s)| ≤ _
      calc
        _ ≤ |c d l T (j + s) - integrateSigned (B T (j + s)) (F d l)| +
            |integrateSigned (B T (j + s)) (F d l) - b T (j + s)| := abs_sub_le _ _ _
        _ ≤ C₀ * (d ^ θ₀ + l.toReal ^ (-θ₀)) + M * (d + l.toReal⁻¹) * (2 + C₀) * C₀ :=
          add_le_add hfirst hsecond
        _ ≤ C * (d ^ θ + l.toReal ^ (-θ)) := by
          apply (add_le_add (mul_le_mul_of_nonneg_left hδ hC₀.le)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hδ' hM) (by positivity)) hC₀.le)).trans_eq
          dsimp only [C]
          ring
  · intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ u G hG
    let D := fun j => ∫ T, c d l T j ∂m
    have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨hw.d_pos, hw.d_le_one⟩
    obtain ⟨hf, hp, hb⟩ := product_data (f d l) (hfg d hd l hl hlt).1
    have hci (j : ℕ) (hj : j ≤ k + s) := average_integrable m (fun T => A d l T j)
      (fun S hS => (hmeas _ hj S hS).2 d l) hf hb hC₀.le
      (hm.mono fun _ hT => massA hd hl hlt hT hj)
    have hzero (j : ℕ) (hj : j < s) : D j = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hm] with T hT
      have hz := (hgauss T hT l hl d hd.1 hd.2).2.2 j (by omega)
        (f d l) (hfg d hd l hl hlt).1 Finset.univ
        (fun i _ => (hfg d hd l hl hlt).2.1 T hT i)
      rw [ite_eq_right hlt.ne] at hz
      exact hz (Or.inl (by simp only [Finset.card_univ, Fintype.card_fin]; omega))
    have hpt : ∀ᵐ T ∂m, |G T - expansionPolynomial (k + s) u (c d l T)| ≤
        C₀ * u ^ (k + s + 1) := by
      filter_upwards [hm] with T hT
      obtain ⟨ν, hν, hrem⟩ := herror Ω P l ξ hξ hl hlt d v hw μ hμ T hT
      have eq := (hν.2 (F d l) hf hp hb).2
      have hh := test_bound (ν - expansionPolynomial (k + s) u (A d l T)) (F d l)
        zero_le_one (mul_nonneg hC₀.le (pow_nonneg hw.coupling_pos.le _)) hb hrem
      rw [expansionPolynomial, OneStep.integrateSigned_sub_sum _ _ _ _ _ hf hb,
        one_mul, eq] at hh
      exact hh
    let Q := fun T => expansionPolynomial (k + s) u (c d l T)
    have hQi : Integrable Q m := by
      unfold Q expansionPolynomial
      exact integrable_finsetSum _ fun j hj => (hci j (by simpa using hj)).const_mul _
    have hGi : Integrable G m := by
      have hdiff : Integrable (fun T => G T - Q T) m :=
        (integrable_const (C₀ * u ^ (k + s + 1))).mono'
          (hG.sub hQi.aestronglyMeasurable) (by simpa only [Real.norm_eq_abs] using hpt)
      refine (hdiff.add hQi).congr (ae_of_all _ fun T => ?_)
      exact sub_add_cancel (G T) (Q T)
    have hQ : (∫ T, Q T ∂m) = expansionPolynomial (k + s) u D := by
      simp only [Q, expansionPolynomial, smul_eq_mul]
      rw [integral_finsetSum _ fun j hj => (hci j (by simpa using hj)).const_mul _]
      simp only [D, c, F, integral_const_mul]
    have hr : |(∫ T, G T ∂m) - expansionPolynomial (k + s) u D| ≤ C₀ * u ^ (k + s + 1) := by
      rw [← hQ, ← integral_sub hGi hQi]
      exact average_bound m hpt
    have hu : 0 < u := hw.coupling_pos
    rw [ExpansionError, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((divide_remainder k s hu hzero hr).trans
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hu.le _)))

end KPZ.MatrixEntryProof
