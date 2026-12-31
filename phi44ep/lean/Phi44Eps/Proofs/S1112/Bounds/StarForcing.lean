module

public import Phi44Eps.Proofs.S1112.Bounds.PairWeights
import Phi44Eps.Proofs.S10.Calculus.Transport
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Uniform estimates for the independent legs in the vertex forcing

Paper lines 4463–4471. A star with a traced leg receives one factor of the
small coupling from that leg, including in its inverse-square moment.
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Bounds

public theorem vertexWeight_integral {m : ℕ} [NeZero m] (μ : Measure (Fin m → Space)) :
    ∫⁻ z, vertexWeight z ∂μ = (∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂μ) + ∫⁻ z, inverseSquare (z 0 - z 1) ∂μ := by
  have hw : Measurable (fun z : Fin m → Space => ENNReal.ofReal (1 + configDiam z ^ 2)) :=
    ((continuous_const.add (KernelNorm.continuous_configDiam.pow 2)).measurable).ennreal_ofReal
  unfold vertexWeight
  rw [lintegral_add_left hw]

public theorem star_weights (P T : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure T] (N J E : ℝ≥0∞)
    (hp : ∫⁻ x, spatialMoment x ∂P ≤ N) (ht : ∫⁻ x, spatialMoment x ∂T ≤ N * E)
    (hpp : ∫⁻ p, inverseSquare (p.1 - p.2) ∂P.prod P ≤ J)
    (hpt : ∫⁻ p, inverseSquare (p.1 - p.2) ∂P.prod T ≤ J * E) :
    (∫⁻ z : Fin 4 → Space, vertexWeight z ∂starConfig (fun _ => P)) ≤ 16 * N ^ 4 + J * N ^ 2 ∧
    ∀ i : Fin 4, (∫⁻ z, vertexWeight z ∂starConfig (Function.update (fun _ => P) i T)) ≤ (16 * N ^ 4 + J * N ^ 2) * E := by
  have hmP := (mass_le_spatialMoment P).trans hp
  have hmT := (mass_le_spatialMoment T).trans ht
  have htp : ∫⁻ p, inverseSquare (p.1 - p.2) ∂T.prod P ≤ J * E := (pair_inverse_swap P T).trans_le hpt
  constructor
  · rw [vertexWeight_integral, star_inverse_eq]
    refine add_le_add ?_ ?_
    · simpa only [Fin.prod_const, Fintype.card_fin] using star_polynomial_bound (fun _ => P) (fun _ => N) (fun _ => hp)
    · rw [pow_two, ← mul_assoc]; exact mul_le_mul' (mul_le_mul' hpp hmP) hmP
  · intro i
    let ν : Fin 4 → Measure Space := Function.update (fun _ => P) i T
    let M : Fin 4 → ℝ≥0∞ := Function.update (fun _ => N) i (N * E)
    have hfin : ∀ j, IsFiniteMeasure (ν j) := by
      intro j; by_cases h : j = i
      · subst j; simpa only [ν, Function.update_self] using (inferInstance : IsFiniteMeasure T)
      · simpa only [ν, Function.update_of_ne h] using (inferInstance : IsFiniteMeasure P)
    have hM (j : Fin 4) : ∫⁻ x, spatialMoment x ∂ν j ≤ M j := by
      by_cases h : j = i
      · subst j; simpa only [ν, M, Function.update_self] using ht
      · simpa only [ν, M, Function.update_of_ne h] using hp
    have hprod : ∏ j, M j = N ^ 4 * E := by
      rw [Fin.prod_univ_four]
      fin_cases i <;> simp [M] <;> ring
    have hi : ∫⁻ z, vertexWeight z ∂starConfig ν ≤ (16 * N ^ 4 + J * N ^ 2) * E := by
      rw [vertexWeight_integral, star_inverse_eq, add_mul, mul_assoc (16 : ℝ≥0∞)]
      refine add_le_add ((star_polynomial_bound ν M hM).trans_eq (by rw [hprod])) ?_
      fin_cases i
      · change (∫⁻ p, inverseSquare (p.1 - p.2) ∂T.prod P) * P univ * P univ ≤ _
        exact (mul_le_mul' (mul_le_mul' htp hmP) hmP).trans_eq (by ring)
      · change (∫⁻ p, inverseSquare (p.1 - p.2) ∂P.prod T) * P univ * P univ ≤ _
        exact (mul_le_mul' (mul_le_mul' hpt hmP) hmP).trans_eq (by ring)
      · change (∫⁻ p, inverseSquare (p.1 - p.2) ∂P.prod P) * T univ * P univ ≤ _
        exact (mul_le_mul' (mul_le_mul' hpp hmT) hmP).trans_eq (by ring)
      · change (∫⁻ p, inverseSquare (p.1 - p.2) ∂P.prod P) * P univ * T univ ≤ _
        exact (mul_le_mul' (mul_le_mul' hpp hmP) hmT).trans_eq (by ring)
    exact hi

private theorem variation_signedDiff_le {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (signedDiff μ ν).variation ≤ μ + ν := by
  rw [signedDiff, dite_eq_left ⟨inferInstance, inferInstance⟩]
  exact VectorMeasure.variation_sub_le.trans_eq (by rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure])

private theorem finite_of_weight (μ : Measure (Fin 4 → Space)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (h : ∫⁻ z, vertexWeight z ∂μ ≤ M) : IsFiniteMeasure μ := by
  have h1 : μ univ ≤ ∫⁻ z, vertexWeight z ∂μ := by
    rw [← lintegral_one]
    refine lintegral_mono fun z => ?_
    unfold vertexWeight
    refine le_trans ?_ le_self_add
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg (configDiam z)])
  exact ⟨(h1.trans h).trans_lt (lt_top_iff_ne_top.mpr hM)⟩

public theorem forcing_weight_bound (ε : ℝ) (_he : 0 ≤ ε) {G W Q : ℝ≥0∞}
    (hG : G ≠ ∞) (hW : W ≠ ∞) (hQ : Q ≠ ∞)
    (hg : ENNReal.ofReal (6 * fixedCoupling ε) ≤ G * ENNReal.ofReal ε)
    (hs : ∫⁻ z, vertexWeight z ∂fixedCutStar ε 1 ≤ W)
    (hu : ∀ i : Fin 4, ∫⁻ z, vertexWeight z ∂starConfig (Function.update (fun _ => fixedCutCov ε 1) i (pairTrace ε 1 (fixedCutShape ε 2 1))) ≤ W * ENNReal.ofReal ε)
    (hv : ∫⁻ z, vertexWeight z ∂configTrace (cutDensity ε 1) (m := 4) (fixedCutShape ε 3 1) ≤ Q * ENNReal.ofReal ε ^ 2) :
    ∫⁻ z, vertexWeight z ∂(vertexForcing ε 1).variation ≤ (3 * G * W + ENNReal.ofReal (1 / 2) * Q) * ENNReal.ofReal ε ^ 2 := by
  let E := ENNReal.ofReal ε
  let H := ENNReal.ofReal (1 / 2)
  let ν : Fin 4 → Measure (Fin 4 → Space) := fun i => starConfig (Function.update (fun _ => fixedCutCov ε 1) i (pairTrace ε 1 (fixedCutShape ε 2 1)))
  let μ₁ := ENNReal.ofReal (6 * fixedCoupling ε) • (E • fixedCutStar ε 1 + H • ∑ i, ν i)
  let μ₂ := H • configTrace (cutDensity ε 1) (m := 4) (fixedCutShape ε 3 1)
  have hμ₁ : ∫⁻ z, vertexWeight z ∂μ₁ ≤ 3 * G * W * E ^ 2 := by
    dsimp [μ₁]
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
    calc
      _ ≤ G * E * (E * W + H * ∑ i : Fin 4, W * E) := by
        refine mul_le_mul' hg (add_le_add (mul_le_mul' le_rfl hs) (mul_le_mul' le_rfl (sum_le_sum fun i _ => hu i)))
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        have hH : H * 4 = 2 := by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
          dsimp [H]
          rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
          norm_num
        rw [← mul_assoc H 4, hH]
        ring
  have hμ₂ : ∫⁻ z, vertexWeight z ∂μ₂ ≤ H * Q * E ^ 2 := by
    rw [show μ₂ = H • configTrace (cutDensity ε 1) (m := 4) (fixedCutShape ε 3 1) from rfl, lintegral_smul_measure, smul_eq_mul, mul_assoc]
    exact mul_le_mul' le_rfl hv
  have hE : E ≠ ∞ := ENNReal.ofReal_ne_top
  have h1 : IsFiniteMeasure μ₁ := finite_of_weight _ (by finiteness) hμ₁
  have h2 : IsFiniteMeasure μ₂ := finite_of_weight _ (by finiteness) hμ₂
  have heq : vertexForcing ε 1 = signedDiff μ₁ μ₂ := by simp [vertexForcing, μ₁, μ₂, E, H, ν]
  rw [heq]
  refine (lintegral_mono' (variation_signedDiff_le μ₁ μ₂) le_rfl).trans ?_
  rw [lintegral_add_measure, add_mul]
  exact add_le_add hμ₁ hμ₂

end Phi44Eps.Proofs.Bounds
