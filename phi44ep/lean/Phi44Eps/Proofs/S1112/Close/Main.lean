module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.Close.Mass
import Phi44Eps.Proofs.S1112.Close.Join
import Phi44Eps.Proofs.S8.Mass.Kernels

/-!
# Two close points (Lemma 12.2)

Paper lines 4379–4409. Test the scale equation on the difference of the
first two labels. The trace has a nonnegative integral and can be dropped;
the two displaced labels have bounded Gaussian averages, and the other
labels contribute the jump mass times the original test. The gap between
the shape scaling power minus two and these remaining displacement terms
is uniformly positive. The Gaussian regularization then increases to the
inverse-square weight.
-/

public noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs

namespace ClosePoints

private theorem finite_trace {m : ℕ} (μ : Measure (Fin (m + 2) → Space)) [IsFiniteMeasure μ]
    (ε : ℝ) (hp : 0 ≤ alphaExp ε * cutMass ε 1) : IsFiniteMeasure (configTrace (cutDensity ε 1) μ) := by
  let K := alphaExp ε * cutMass ε 1 * (4 * Real.pi) ^ (-(3 / 2) : ℝ)
  have hb (x : Space) : cutDensity ε 1 x ≤ K := by
    simp only [cutDensity, spaceHeatKernel, one_pow, mul_one, K]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) hp
  constructor
  rw [configTrace, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (hb _))) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem cosine_zero (P : Measure Space) : measureFourier P 0 = P.real Set.univ := by simp [measureFourier]
private theorem cosine_neg (P : Measure Space) (q : Space) : measureFourier P (-q) = measureFourier P q := by simp [measureFourier]

private theorem coeff_four (ε : ℝ) (P : Measure Space) (q : Space) :
    ∑ i : Fin 4, cutDensityFourier ε 1 (pairFreq (0 : Fin 4) 1 q i) * measureFourier P (pairFreq (0 : Fin 4) 1 q i) =
      2 * (alphaExp ε * cutMass ε 1) * Real.exp (-‖q‖ ^ 2) * measureFourier P q +
        2 * (alphaExp ε * cutMass ε 1 * P.real Set.univ) := by
  rw [pairFreq_four]
  simp [Fin.sum_univ_succ, cutDensityFourier, cosine_zero, cosine_neg]
  ring

private theorem coeff_six (ε : ℝ) (P : Measure Space) (q : Space) :
    ∑ i : Fin 6, cutDensityFourier ε 1 (pairFreq (0 : Fin 6) 1 q i) * measureFourier P (pairFreq (0 : Fin 6) 1 q i) =
      2 * (alphaExp ε * cutMass ε 1) * Real.exp (-‖q‖ ^ 2) * measureFourier P q +
        4 * (alphaExp ε * cutMass ε 1 * P.real Set.univ) := by
  rw [pairFreq_six]
  simp [Fin.sum_univ_succ, cutDensityFourier, cosine_zero, cosine_neg]
  ring

private def movingTerm (p : ℝ) (P μ : Measure Space) (q : Space) : ℝ :=
  2 * p * Real.exp (-‖q‖ ^ 2) * measureFourier P q * measureFourier μ q

private theorem abs_movingTerm_le {p : ℝ} (hp : 0 ≤ p) (P μ : Measure Space)
    [IsFiniteMeasure P] [IsFiniteMeasure μ] (q : Space) :
    |movingTerm p P μ q| ≤ 2 * (p * P.real Set.univ) * μ.real Set.univ * Real.exp (-‖q‖ ^ 2) := by
  simp only [movingTerm, abs_mul, abs_of_nonneg hp, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc _ ≤ 2 * p * Real.exp (-‖q‖ ^ 2) * P.real Set.univ * μ.real Set.univ := by
        gcongr
        · exact abs_cosine_le P q
        · exact abs_cosine_le μ q
    _ = _ := by ring

private theorem integrable_exp_freq (L : ℝ) : Integrable (fun q : Space => Real.exp (-‖q‖ ^ 2)) (frequencyLaw L) :=
  Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun q => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

private theorem moving_integrable {p : ℝ} (hp : 0 ≤ p) (P μ : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure μ] (L : ℝ) :
    Integrable (movingTerm p P μ) (frequencyLaw L) := by
  have hm : Measurable (movingTerm p P μ) :=
    ((measurable_const.mul (show Measurable fun q : Space => Real.exp (-‖q‖ ^ 2) by fun_prop)).mul
      (measurable_cosine P)).mul (measurable_cosine μ)
  have hP0 : 0 ≤ P.real Set.univ := ENNReal.toReal_nonneg
  have hμ0 : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
  refine ((integrable_exp_freq L).const_mul (2 * (p * P.real Set.univ) * μ.real Set.univ)).mono' hm.aestronglyMeasurable (.of_forall fun q => ?_)
  exact abs_movingTerm_le hp P μ q

private theorem moving_bound {p : ℝ} (hp : 0 ≤ p) (P μ : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure μ]
    {L : ℝ} (hL : 0 ≤ L) :
    ∫ q, movingTerm p P μ q ∂frequencyLaw L ≤ 2 * (p * P.real Set.univ) * μ.real Set.univ := by
  let C := 2 * (p * P.real Set.univ) * μ.real Set.univ
  have hP0 : 0 ≤ P.real Set.univ := ENNReal.toReal_nonneg
  have hμ0 : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
  calc _ ≤ ∫ q, C * Real.exp (-‖q‖ ^ 2) ∂frequencyLaw L :=
        integral_mono (moving_integrable hp P μ L) ((integrable_exp_freq L).const_mul C) fun q =>
          (le_abs_self _).trans (abs_movingTerm_le hp P μ q)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_of_le_one_right (by dsimp [C]; positivity) (frequencyLaw_gauss_bound hL)

/-- The integrated stationary equation, with the nonnegative trace removed. -/
private theorem tested_flow {P μ τ : Measure Space} [IsFiniteMeasure P] [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    (hμ : Integrable (fun x : Space => ‖x‖) μ) {L p : ℝ} (hL : 0 ≤ L) (hp : 0 ≤ p) (k β : ℝ)
    (J : Space → ℝ) (hJ : Integrable J (frequencyLaw L))
    (hFlow : ∀ q : Space, β * measureFourier μ q + radialCos μ q = movingTerm p P μ q +
      k * (p * P.real Set.univ) * measureFourier μ q + J q - (1 / 2) * measureFourier τ q) :
    (β - 2 - k * (p * P.real Set.univ)) * (∫ x, regularizer L x ∂μ) ≤
      2 * (p * P.real Set.univ) * μ.real Set.univ + ∫ q, J q ∂frequencyLaw L := by
  have h := test_radial_lower hμ hL β
  simp_rw [hFlow] at h
  have hm := moving_integrable hp P μ L
  have hs := (integrable_cosine μ (frequencyLaw L)).const_mul (k * (p * P.real Set.univ))
  have ht := (integrable_cosine τ (frequencyLaw L)).const_mul (1 / 2 : ℝ)
  have hms : Integrable (fun q => movingTerm p P μ q + k * (p * P.real Set.univ) * measureFourier μ q) (frequencyLaw L) := hm.add hs
  have hmsJ : Integrable (fun q => movingTerm p P μ q + k * (p * P.real Set.univ) * measureFourier μ q + J q) (frequencyLaw L) := hms.add hJ
  rw [integral_sub hmsJ ht, integral_add hms hJ, integral_add hm hs] at h
  have hFour : ∫ q, measureFourier μ q ∂frequencyLaw L = ∫ x, regularizer L x ∂μ :=
    average_cosine (f := id) measurable_id hL
  have hTrace : ∫ q, measureFourier τ q ∂frequencyLaw L = ∫ x, regularizer L x ∂τ :=
    average_cosine (f := id) measurable_id hL
  simp only [integral_const_mul, hFour, hTrace] at h
  have ht0 : 0 ≤ ∫ x, regularizer L x ∂τ := integral_nonneg fun x => regularizer_nonneg hL x
  have hmb := moving_bound hp P μ hL
  linarith only [h, ht0, hmb]

end ClosePoints

open ClosePoints in
/-- **Lemma 12.2** (`l.ampl.close`, paper lines 4379–4409). -/
theorem closeTwoPoints_of (_h1 : Phi44Eps.ShiftedCovariance.partClose.Stmt)
    (_h2 : Phi44Eps.SpreadLawTransform.Stmt) (h3 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt)
    (h4 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (_h5 : Phi44Eps.CutoffFixedPointData.partDensity.Stmt)
    (h6 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt) : Phi44Eps.CloseTwoPoints.Stmt := by
  obtain ⟨B, eA, hB, heA, HA⟩ := exists_displacement_mass_upper h3 h4
  obtain ⟨eF, heF, HF⟩ := h3
  obtain ⟨C, eM, heM, HM⟩ := h4
  obtain ⟨eS, heS, HS⟩ := h6
  obtain ⟨d, hd, D, HD⟩ := InsertionMass.exists_cutMass_bounds (R₀ := 1) le_rfl
  let K := |C|
  have hK : 0 ≤ K := abs_nonneg _
  let Cclose := 12 * K + 520 * D * K ^ 2
  let e₀ := min eA (min eF (min eM (min eS (min (1 / 5) (1 / (8 * (B + 1)))))))
  refine ⟨Cclose, e₀, by dsimp [e₀]; positivity, ?_⟩
  intro ε hε hlt
  obtain ⟨ea, ef, em, es, e5, eb⟩ : ε < eA ∧ ε < eF ∧ ε < eM ∧ ε < eS ∧ ε < 1 / 5 ∧ ε < 1 / (8 * (B + 1)) := by
    simpa only [e₀, lt_min_iff] using hlt
  have hBε : B * ε ≤ 1 / 8 := by
    have := (lt_div_iff₀ (show 0 < 8 * (B + 1) by positivity)).mp eb
    nlinarith only [this, hε]
  have hdε := HD ε ⟨hε.le, e5.le⟩
  have hD : 0 ≤ D := hd.le.trans (hdε.1.trans hdε.2)
  have hα : 0 ≤ alphaExp ε ∧ alphaExp ε ≤ 2 := by unfold alphaExp; constructor <;> linarith
  let p := alphaExp ε * cutMass ε 1
  have hp : 0 ≤ p := mul_nonneg hα.1 (hd.le.trans hdε.1)
  have hpD : p ≤ 2 * D := mul_le_mul hα.2 hdε.2 (hd.le.trans hdε.1) (by norm_num)
  let P := fixedCutCov ε 1
  let V₂ := fixedCutShape ε 2 1
  let V₃ := fixedCutShape ε 3 1
  let V₄ := fixedCutShape ε 4 1
  let : IsFiniteMeasure P := fixedCutCov_finite ε 1
  let : IsFiniteMeasure V₂ := fixedCutShape_finite ε 2 1
  let : IsFiniteMeasure V₃ := fixedCutShape_finite ε 3 1
  let : IsFiniteMeasure V₄ := fixedCutShape_finite ε 4 1
  let a := p * P.real Set.univ
  have ha0 : 0 ≤ a := mul_nonneg hp ENNReal.toReal_nonneg
  have ha := HA ε hε ea
  change a ≤ alphaExp ε + B * ε at ha
  have ha3 : a ≤ 3 := by linarith only [ha, hα.2, hBε]
  let μ₂ := pairMarginal V₂ (0 : Fin 4) 1
  let μ₃ := pairMarginal V₃ (0 : Fin 6) 1
  let T₂ := configTrace (cutDensity ε 1) (m := 4) V₃
  let T₃ := configTrace (cutDensity ε 1) (m := 6) V₄
  let : IsFiniteMeasure T₂ := finite_trace V₃ ε hp
  let : IsFiniteMeasure T₃ := finite_trace V₄ ε hp
  let τ₂ := pairMarginal T₂ 0 1
  let τ₃ := pairMarginal T₃ 0 1
  have hM₂ := (HM ε hε em).2 2 (Or.inl rfl)
  have hM₃ := (HM ε hε em).2 3 (Or.inr rfl)
  have hμ₂ := pairMarginal_firstMoment V₂ 0 1 hM₂
  have hμ₃ := pairMarginal_firstMoment V₃ 0 1 hM₃
  have hm₂ : μ₂.real Set.univ ≤ K * ε := by
    change (pairMarginal V₂ 0 1).real Set.univ ≤ _
    rw [pairMarginal_mass]
    refine mass_le_of_moment (by positivity) (fun _ => le_add_of_nonneg_right (sq_nonneg _)) (hM₂.trans ?_)
    exact ENNReal.ofReal_le_ofReal (by simpa [K] using mul_le_mul_of_nonneg_right (le_abs_self C) hε.le)
  have hm₃ : μ₃.real Set.univ ≤ K * ε ^ 2 := by
    change (pairMarginal V₃ 0 1).real Set.univ ≤ _
    rw [pairMarginal_mass]
    refine mass_le_of_moment (by positivity) (fun _ => le_add_of_nonneg_right (sq_nonneg _)) (hM₃.trans ?_)
    exact ENNReal.ofReal_le_ofReal (by simpa [K] using mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε))
  have hflow := HF ε hε ef 1 one_pos
  have hEven : IsEvenMeasure V₂ := ((HS ε hε es 1 one_pos).2 2 (by norm_num)).1
  have hpoint₂ (q : Space) : shapePower ε 2 * measureFourier μ₂ q + radialCos μ₂ q =
      movingTerm p P μ₂ q + 2 * a * measureFourier μ₂ q + 0 - (1 / 2) * measureFourier τ₂ q := by
    have H := (fixedCutShape_pair_deriv ε 2 0 1 q hμ₂).unique (hflow.2.1 (pairFreq (0 : Fin 4) 1 q) (pairFreq_sum _ _ _))
    simp only [inv_one, one_mul, configFourier_pair] at H
    rw [coeff_four] at H
    refine H.trans ?_
    dsimp [movingTerm, a, p, P, μ₂, τ₂, V₂, T₂, V₃]
    ring
  have hpoint₃ (q : Space) : shapePower ε 3 * measureFourier μ₃ q + radialCos μ₃ q =
      movingTerm p P μ₃ q + 4 * a * measureFourier μ₃ q + joinTerm p V₂ q - (1 / 2) * measureFourier τ₃ q := by
    have H := (fixedCutShape_pair_deriv ε 3 0 1 q hμ₃).unique (hflow.2.2 (pairFreq (0 : Fin 6) 1 q) (pairFreq_sum _ _ _))
    simp only [inv_one, one_mul, configFourier_pair] at H
    have hJ : ∑ B' ∈ tripleSplits, cutDensityFourier ε 1 (∑ i ∈ B', pairFreq (0 : Fin 6) 1 q i) *
        configFourier V₂ (tripleFrequencies (pairFreq (0 : Fin 6) 1 q) B') *
        configFourier V₂ (tripleFrequencies (pairFreq (0 : Fin 6) 1 q) B'ᶜ) = joinTerm p V₂ q := by
      rw [joinTerm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun B' hB' => join_transform_eq ε V₂ hEven hB' q
    rw [coeff_six, hJ] at H
    refine H.trans ?_
    dsimp [movingTerm, a, p, P, μ₃, τ₃, V₃, T₃, V₄]
    ring
  have hGap₂ : (1 / 2 : ℝ) ≤ shapePower ε 2 - 2 - 2 * a := by
    norm_num [shapePower]
    linarith only [ha, hBε]
  have hGap₃ : (1 / 2 : ℝ) ≤ shapePower ε 3 - 2 - 4 * a := by
    norm_num [shapePower]
    linarith only [ha, hBε, hα.2]
  have hF₂ (L : ℝ) (hL : 0 ≤ L) : ∫ x, regularizer L x ∂μ₂ ≤ 12 * K * ε := by
    have ht := tested_flow hμ₂ hL hp 2 (shapePower ε 2) (fun _ => 0) (integrable_const _) hpoint₂
    simp only [integral_zero, add_zero] at ht
    change (shapePower ε 2 - 2 - 2 * a) * (∫ x, regularizer L x ∂μ₂) ≤ 2 * a * μ₂.real Set.univ at ht
    have hF0 : 0 ≤ ∫ x, regularizer L x ∂μ₂ := integral_nonneg fun x => regularizer_nonneg hL x
    have hgap := mul_le_mul_of_nonneg_right hGap₂ hF0
    have hprod := mul_le_mul ha3 hm₂ ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith only [ht, hgap, hprod]
  have hF₃ (L : ℝ) (hL : 0 ≤ L) : ∫ x, regularizer L x ∂μ₃ ≤ Cclose * ε ^ 2 := by
    have ht := tested_flow hμ₃ hL hp 4 (shapePower ε 3) (joinTerm p V₂) (integrable_joinTerm p V₂ L) hpoint₃
    change (shapePower ε 3 - 2 - 4 * a) * (∫ x, regularizer L x ∂μ₃) ≤
      2 * a * μ₃.real Set.univ + ∫ q, joinTerm p V₂ q ∂frequencyLaw L at ht
    have hF0 : 0 ≤ ∫ x, regularizer L x ∂μ₃ := integral_nonneg fun x => regularizer_nonneg hL x
    have hgap := mul_le_mul_of_nonneg_right hGap₃ hF0
    have hJ := joinTerm_bound hp V₂ hL
    have hEq : ∫ z, regularizer L (z 0 - z 1) ∂V₂ = ∫ x, regularizer L x ∂μ₂ := by
      change _ = ∫ x, regularizer L x ∂pairMarginal V₂ 0 1
      rw [pairMarginal, integral_map (by fun_prop) (measurable_regularizer hL).aestronglyMeasurable]
    rw [hEq, ← pairMarginal_mass V₂ 0 1] at hJ
    have hF2pos : 0 ≤ ∫ x, regularizer L x ∂μ₂ := integral_nonneg fun x => regularizer_nonneg hL x
    have hj : ∫ q, joinTerm p V₂ q ∂frequencyLaw L ≤ 260 * D * K ^ 2 * ε ^ 2 := by
      refine hJ.trans ?_
      calc _ ≤ (2 * D) * 10 * ((12 * K * ε) * (K * ε) + (K * ε) ^ 2) := by gcongr; exact hF₂ L hL
        _ = _ := by ring
    have hprod := mul_le_mul ha3 hm₃ ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    dsimp [Cclose]
    nlinarith only [ht, hgap, hj, hprod]
  constructor
  · refine lintegral_inv_sq_le (μ := V₂) (f := fun z => z 0 - z 1) (by fun_prop) ?_
    intro L hL
    have H := hF₂ L hL
    change (∫ x, regularizer L x ∂pairMarginal V₂ 0 1) ≤ _ at H
    rw [pairMarginal, integral_map (by fun_prop) (measurable_regularizer hL).aestronglyMeasurable] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 520 * D * K ^ 2)) hε.le)
  · refine lintegral_inv_sq_le (μ := V₃) (f := fun z => z 0 - z 1) (by fun_prop) ?_
    intro L hL
    have H := hF₃ L hL
    change (∫ x, regularizer L x ∂pairMarginal V₃ 0 1) ≤ _ at H
    rw [pairMarginal, integral_map (by fun_prop) (measurable_regularizer hL).aestronglyMeasurable] at H
    exact H

end Phi44Eps.Proofs
