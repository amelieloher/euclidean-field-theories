module

public import Phi44Eps.Proofs.S1112.Close.Test
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.CutoffData.Join
import Phi44Eps.Proofs.S1112.CutoffData.Cosines

/-!
# The joined fourth cumulants in the close-points estimate

Paper lines 4397 and 4402–4404. Two labels in the same triple retain
their difference in the original fourth cumulant. Labels in separate
triples have the additional independent Gaussian displacement.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.ClosePoints

private theorem regularizer_heat_shift {L : ℝ} (hL : 0 ≤ L) (a : Space) :
    ∫ v, regularizer L (a - v) ∂heatLaw ≤ 1 := by
  have h := average_cosine (μ := heatLaw) (f := fun v => a - v) (by fun_prop) hL
  rw [← h]
  have he (q : Space) : ∫ v, Real.cos ⟪q, a - v⟫ ∂heatLaw = Real.cos ⟪q, a⟫ * Real.exp (-‖q‖ ^ 2) := by
    have H := CutoffData.integral_cos_add CutoffData.heatLaw_even (-(innerSL ℝ q)) (⟪q, a⟫)
    simp only [neg_apply, innerSL_apply_apply, Real.cos_neg, CutoffData.integral_heatLaw_cos] at H
    simpa only [inner_sub_right, sub_eq_add_neg, inner_add_right, inner_neg_right] using H
  simp_rw [he]
  have hi : Integrable (fun q : Space => Real.cos ⟪q, a⟫ * Real.exp (-‖q‖ ^ 2)) (frequencyLaw L) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have he' : Integrable (fun q : Space => Real.exp (-‖q‖ ^ 2)) (frequencyLaw L) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun q => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  exact (integral_mono hi he' fun q => mul_le_of_le_one_left (Real.exp_pos _).le (Real.cos_le_one _)).trans (frequencyLaw_gauss_bound hL)

/-- The two-label marginal of a joined pair of fourth cumulants. -/
def joinMarginal (μ : Measure (Fin 4 → Space)) (B : Finset (Fin 6)) : Measure Space :=
  pairMarginal (measureJoin heatLaw B μ μ) 0 1

instance instCloseJoinMarginalFinite (μ : Measure (Fin 4 → Space)) [IsFiniteMeasure μ]
    (B : Finset (Fin 6)) : IsFiniteMeasure (joinMarginal μ B) := by
  let : IsFiniteMeasure (measureJoin heatLaw B μ μ) := Measure.isFiniteMeasure_map _ _
  unfold joinMarginal
  infer_instance

private theorem join_diff_same {B : Finset (Fin 6)} (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    (z z' : Fin 4 → Space) (v : Space) : joinPoints B z z' v 0 - joinPoints B z z' v 1 = z 0 - z 1 := by
  have hf0 : {j ∈ B | j < (0 : Fin 6)} = ∅ := by ext j; simp
  have hf1 : {j ∈ B | j < (1 : Fin 6)} = {0} := by
    ext j
    fin_cases j <;> simp [h0]
  simp only [joinPoints, ite_eq_left h0, ite_eq_left h1, hf0, hf1, Finset.card_empty, Finset.card_singleton, pointAt]
  norm_num

private theorem join_diff_cross {B : Finset (Fin 6)} (h0 : 0 ∈ B) (h1 : 1 ∉ B)
    (z z' : Fin 4 → Space) (v : Space) :
    joinPoints B z z' v 0 - joinPoints B z z' v 1 =
      (joinPoints B z z' 0 0 - joinPoints B z z' 0 1) - v := by
  simp only [joinPoints, ite_eq_left h0, ite_eq_right h1, zero_add]
  abel

/-- Each of the two cases in the last line of paper display 4402. -/
theorem join_regularizer_bound (μ : Measure (Fin 4 → Space)) [IsFiniteMeasure μ] {B : Finset (Fin 6)}
    (hB : B ∈ tripleSplits) {L : ℝ} (hL : 0 ≤ L) :
    ∫ x, regularizer L x ∂joinMarginal μ B ≤
      (∫ z, regularizer L (z 0 - z 1) ∂μ) * μ.real Set.univ + (μ.real Set.univ) ^ 2 := by
  let J := measureJoin heatLaw B μ μ
  let : IsFiniteMeasure J := Measure.isFiniteMeasure_map _ _
  have h0 : 0 ∈ B := (show B.card = 3 ∧ 0 ∈ B by simpa [tripleSplits] using hB).2
  have hm : Measurable (fun p : ((Fin 4 → Space) × (Fin 4 → Space)) × Space =>
      joinPoints B p.1.1 p.1.2 p.2 0 - joinPoints B p.1.1 p.1.2 p.2 1) :=
    (measurable_pi_apply 0).comp (measurable_joinPoints B) |>.sub ((measurable_pi_apply 1).comp (measurable_joinPoints B))
  have hi := integrable_regularizer (μ := (μ.prod μ).prod heatLaw) hm hL
  have hEq : ∫ x, regularizer L x ∂joinMarginal μ B =
      ∫ p, regularizer L (joinPoints B p.1.1 p.1.2 p.2 0 - joinPoints B p.1.1 p.1.2 p.2 1) ∂(μ.prod μ).prod heatLaw := by
    rw [joinMarginal, pairMarginal, integral_map (by fun_prop : Measurable (fun z : Fin 6 → Space => z 0 - z 1)).aemeasurable
      (measurable_regularizer hL).aestronglyMeasurable, measureJoin]
    have he := integral_map (μ := (μ.prod μ).prod heatLaw) (measurable_joinPoints (m := 4) (m' := 4) B).aemeasurable
      ((measurable_regularizer hL).comp (by fun_prop : Measurable (fun z : Fin 6 → Space => z 0 - z 1))).aestronglyMeasurable
    exact he
  rw [hEq, integral_prod _ hi]
  have hF : 0 ≤ ∫ z, regularizer L (z 0 - z 1) ∂μ := integral_nonneg fun _ => regularizer_nonneg hL _
  by_cases h1 : 1 ∈ B
  · simp_rw [join_diff_same h0 h1]
    have he (p : (Fin 4 → Space) × (Fin 4 → Space)) :
        ∫ _ : Space, regularizer L (p.1 0 - p.1 1) ∂heatLaw = regularizer L (p.1 0 - p.1 1) := by simp
    simp_rw [he]
    rw [integral_prod _ (integrable_regularizer (μ := μ.prod μ) (by fun_prop) hL)]
    simp only [integral_const, smul_eq_mul, integral_const_mul]
    nlinarith only [sq_nonneg (μ.real Set.univ)]
  · have hb (p : (Fin 4 → Space) × (Fin 4 → Space)) :
        ∫ v, regularizer L (joinPoints B p.1 p.2 v 0 - joinPoints B p.1 p.2 v 1) ∂heatLaw ≤ 1 := by
      calc _ = ∫ v, regularizer L ((joinPoints B p.1 p.2 0 0 - joinPoints B p.1 p.2 0 1) - v) ∂heatLaw :=
            integral_congr_ae (.of_forall fun v => congrArg (regularizer L) (join_diff_cross h0 h1 p.1 p.2 v))
        _ ≤ _ := regularizer_heat_shift hL _
    refine (integral_mono hi.integral_prod_left (integrable_const _) hb).trans ?_
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, ← pow_two]
    exact le_add_of_nonneg_left (mul_nonneg hF ENNReal.toReal_nonneg)

/-- The Fourier expression of a join appearing in the six-point flow at scale one. -/
theorem join_transform_eq (ε : ℝ) (μ : Measure (Fin 4 → Space)) [IsFiniteMeasure μ]
    (hμ : IsEvenMeasure μ) {B : Finset (Fin 6)} (hB : B ∈ tripleSplits) (q : Space) :
    cutDensityFourier ε 1 (∑ i ∈ B, pairFreq (0 : Fin 6) 1 q i) *
        configFourier μ (tripleFrequencies (pairFreq (0 : Fin 6) 1 q) B) *
        configFourier μ (tripleFrequencies (pairFreq (0 : Fin 6) 1 q) Bᶜ) =
      alphaExp ε * cutMass ε 1 * measureFourier (joinMarginal μ B) q := by
  have hcard : B.card = 3 := (show B.card = 3 ∧ 0 ∈ B by simpa [tripleSplits] using hB).1
  have H := CutoffData.integral_cos_join hμ (pairFreq_sum (0 : Fin 6) 1 q) hcard 1
  simp only [one_mul, one_pow, CutoffData.configPair_apply] at H
  change configFourier (measureJoin heatLaw B μ μ) (pairFreq (0 : Fin 6) 1 q) = _ at H
  rw [joinMarginal, ← configFourier_pair, H]
  simp only [cutDensityFourier, one_pow, one_mul, configFourier]
  ring

/-- The sum of the joins, in the cosine equation. -/
def joinTerm (p : ℝ) (μ : Measure (Fin 4 → Space)) (q : Space) : ℝ :=
  p * ∑ B ∈ tripleSplits, measureFourier (joinMarginal μ B) q

theorem integrable_joinTerm (p : ℝ) (μ : Measure (Fin 4 → Space)) [IsFiniteMeasure μ] (L : ℝ) :
    Integrable (joinTerm p μ) (frequencyLaw L) :=
  (integrable_finsetSum tripleSplits (fun B _ => integrable_cosine (joinMarginal μ B) _)).const_mul p

theorem joinTerm_bound {p : ℝ} (hp : 0 ≤ p) (μ : Measure (Fin 4 → Space)) [IsFiniteMeasure μ]
    {L : ℝ} (hL : 0 ≤ L) :
    ∫ q, joinTerm p μ q ∂frequencyLaw L ≤
      p * 10 * ((∫ z, regularizer L (z 0 - z 1) ∂μ) * μ.real Set.univ + (μ.real Set.univ) ^ 2) := by
  unfold joinTerm
  rw [integral_const_mul, integral_finsetSum tripleSplits (fun B _ => integrable_cosine (joinMarginal μ B) _)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hp
  calc _ ≤ ∑ _B ∈ tripleSplits, ((∫ z, regularizer L (z 0 - z 1) ∂μ) * μ.real Set.univ + (μ.real Set.univ) ^ 2) := by
        refine sum_le_sum fun B hB => ?_
        have h := average_cosine (μ := joinMarginal μ B) (f := id) measurable_id hL
        change (∫ q, measureFourier (joinMarginal μ B) q ∂frequencyLaw L) = _ at h
        rw [h]
        exact join_regularizer_bound μ hB hL
    _ = _ := by simp [card_tripleSplits, mul_add]

end Phi44Eps.Proofs.ClosePoints
