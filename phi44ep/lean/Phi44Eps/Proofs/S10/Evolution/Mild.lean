module

public import Phi44Eps.Proofs.S10.Evolution.Family
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Evolution.Primitive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Duhamel's formula for the evolution, dilated to the final length (paper, line 3614)

`IsFlow` is the evolution on `[R₀,R]` with coefficients extended to all lengths by `p`, the projection to the interval. For the image `ν_r` of `μ_r` under `z ↦ (r/R) z` the transport term cancels. The loss
term `-m j(r)` and `b_r` go into an exponential, and the gain term is kept on the right side (`IsFlow.mild`). So the flow of the jumps need not be constructed: its effect on the norm is bounded by Gronwall's
inequality in `Evolution.lean`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

/-- The evolution on `[R₀,R]`, with coefficients that are defined and continuous for all lengths. -/
public structure IsFlow {m : ℕ} (M A R₀ R : ℝ) (p j b : ℝ → ℝ) (Q : ℝ → Measure Space) (μ f : ℝ → SignedMeasure (Fin m → Space)) : Prop where
  pos : 0 < R₀
  le : R₀ ≤ R
  p_continuous : Continuous p
  p_mem : ∀ r, p r ∈ Icc R₀ R
  p_eq : ∀ r ∈ Icc R₀ R, p r = r
  j_continuous : Continuous j
  j_nonneg : ∀ r, 0 ≤ j r
  j_le : ∀ r, j r ≤ 2
  b_continuous : Continuous b
  prob : ∀ r, IsProbabilityMeasure (Q r)
  moment : ∀ r, displacementNormOne (Q r) ≤ ENNReal.ofReal M
  law_continuous : ∀ F : Space → ℝ, Continuous F → (∃ A : ℝ, ∀ v, |F v| ≤ A) → Continuous fun r => ∫ v, F v ∂Q r
  weak : IsWeakFamily μ A
  forcing : IsWeakFamily f A
  equation : ∀ F : (Fin m → Space) → ℝ, IsEvolutionTest F → ∀ r ∈ Icc R₀ R,
    HasDerivWithinAt (fun r => ∫ᵛ z, F z ∂•(μ r))
      (r⁻¹ * (j r * ∑ i : Fin m, (∫ᵛ z, ((∫ v, F (z + Pi.single i v) ∂Q r) - F z) ∂•(μ r)) + b r * (∫ᵛ z, F z ∂•(μ r)) + (∫ᵛ z, F z ∂•(f r)) -
        ∫ᵛ z, fderiv ℝ F z z ∂•(μ r))) (Icc R₀ R) r

variable {m : ℕ} {M A R₀ R : ℝ} {p j b : ℝ → ℝ} {Q : ℝ → Measure Space} {μ f : ℝ → SignedMeasure (Fin m → Space)}

/-- The image of the measure at the length `r` under the dilation by `p(r)/R`. -/
@[expose] public def dilated (p : ℝ → ℝ) (R : ℝ) (μ : ℝ → SignedMeasure (Fin m → Space)) (r : ℝ) : SignedMeasure (Fin m → Space) := (μ r).map fun z i => (p r / R) • z i

/-- The exponent `∫_{R₀}^x (b - m j) dt/t`. -/
@[expose] public def flowExponent (m : ℕ) (R₀ : ℝ) (p j b : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in R₀..x, (b t - m * j t) / p t

namespace IsFlow

public theorem p_pos (h : IsFlow M A R₀ R p j b Q μ f) (r : ℝ) : 0 < p r := h.pos.trans_le (h.p_mem r).1

public theorem R_pos (h : IsFlow M A R₀ R p j b Q μ f) : 0 < R := h.pos.trans_le h.le

private theorem continuous_rate (h : IsFlow M A R₀ R p j b Q μ f) : Continuous fun t => (b t - m * j t) / p t :=
  (h.b_continuous.sub (continuous_const.mul h.j_continuous)).div h.p_continuous fun r => (h.p_pos r).ne'

private theorem hasDerivAt_exponent (h : IsFlow M A R₀ R p j b Q μ f) (x : ℝ) : HasDerivAt (flowExponent m R₀ p j b) ((b x - m * j x) / p x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.continuous_rate.intervalIntegrable _ _) (h.continuous_rate.stronglyMeasurableAtFilter _ _) h.continuous_rate.continuousAt

public theorem continuous_exponent (h : IsFlow M A R₀ R p j b Q μ f) : Continuous (flowExponent m R₀ p j b) :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt_exponent x).continuousAt

/-- The gain term of the jumps, for the point `i`. -/
private def gain (Q : ℝ → Measure Space) (μ : ℝ → SignedMeasure (Fin m → Space)) (R : ℝ) (F : (Fin m → Space) → ℝ) (i : Fin m) (r : ℝ) : ℝ :=
  ∫ᵛ z, (∫ v, F ((r / R) • (z + Pi.single i v)) ∂Q r) ∂•(μ r)

section Form

variable {F : (Fin m → Space) → ℝ} {B L : ℝ}

private theorem gain_bound (h : IsFlow M A R₀ R p j b Q μ f) (hF : IsRegularTest F B L) (r : ℝ) (i : Fin m) (z : Fin m → Space) :
    |∫ v, F ((r / R) • (z + Pi.single i v)) ∂Q r| ≤ B := by
  have := h.prob r
  have h1 := norm_integral_le_of_norm_le_const (μ := Q r) (f := fun v => F ((r / R) • (z + Pi.single i v))) (Filter.Eventually.of_forall fun v => hF.bound _)
  simpa using h1

private theorem gain_integrable (h : IsFlow M A R₀ R p j b Q μ f) (hF : IsRegularTest F B L) (r : ℝ) (i : Fin m) :
    (μ r).Integrable fun z => ∫ v, F ((r / R) • (z + Pi.single i v)) ∂Q r := by
  have := h.prob r
  have := isFiniteMeasure_variation (μ r)
  have hc : Continuous fun p : (Fin m → Space) × Space => F ((r / R) • (p.1 + Pi.single i p.2)) := by
    refine hF.contDiff.continuous.comp ((continuous_fst.add ?_).const_smul (r / R))
    exact (continuous_single i).comp continuous_snd
  have h1 : Integrable (fun z => ∫ v, F ((r / R) • (z + Pi.single i v)) ∂Q r) (μ r).variation :=
    Integrable.of_bound hc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable B (Filter.Eventually.of_forall fun z => h.gain_bound hF r i z)
  simpa [VectorMeasure.Integrable] using h1

private theorem isEvolutionTest_smul (hF : IsRegularTest F B L) (s : ℝ) : IsEvolutionTest fun z => F (s • z) := by simpa using hF.isEvolutionTest_dilate s 0

private theorem smul_integrable (hF : IsRegularTest F B L) (ν : SignedMeasure (Fin m → Space)) (s : ℝ) : ν.Integrable fun z => F (s • z) := by
  have := isFiniteMeasure_variation ν
  have h : Integrable (fun z => F (s • z)) ν.variation :=
    Integrable.of_bound (isEvolutionTest_smul hF s).contDiff.continuous.aestronglyMeasurable B (Filter.Eventually.of_forall fun z => hF.bound _)
  simpa [VectorMeasure.Integrable] using h

/-- The terms of the equation that stay on the right side. -/
private def source (j : ℝ → ℝ) (Q : ℝ → Measure Space) (μ f : ℝ → SignedMeasure (Fin m → Space)) (R : ℝ) (F : (Fin m → Space) → ℝ) (r : ℝ) : ℝ :=
  j r * ∑ i, gain Q μ R F i r + ∫ᵛ z, F ((r / R) • z) ∂•(f r)

/-- In units of the final length there is no transport term. -/
private theorem hasDeriv_form (hm : 1 ≤ m) (h : IsFlow M A R₀ R p j b Q μ f) (hF : IsRegularTest F B L) {r : ℝ} (hr : r ∈ Icc R₀ R) :
    HasDerivWithinAt (fun r => ∫ᵛ z, F ((r / R) • z) ∂•(μ r)) (r⁻¹ * ((b r - m * j r) * (∫ᵛ z, F ((r / R) • z) ∂•(μ r)) + source j Q μ f R F r)) (Icc R₀ R) r := by
  have hr0 : 0 < r := h.pos.trans_le hr.1
  have h1 := h.weak.hasDeriv_dilate hm hF (h.equation _ (isEvolutionTest_smul hF (r / R)) r hr)
  refine h1.congr_deriv ?_
  have e1 : ∫ᵛ z, fderiv ℝ (fun z => F ((r / R) • z)) z z ∂•(μ r) = (r / R) * ∫ᵛ z, fderiv ℝ F ((r / R) • z) z ∂•(μ r) := by
    simp only [hF.fderiv_dilate, ← smul_eq_mul (r / R)]
    rw [VectorMeasure.integral_fun_smul]
  have e2 (i : Fin m) : ∫ᵛ z, ((∫ v, F ((r / R) • (z + Pi.single i v)) ∂Q r) - F ((r / R) • z)) ∂•(μ r) = gain Q μ R F i r - ∫ᵛ z, F ((r / R) • z) ∂•(μ r) :=
    VectorMeasure.integral_fun_sub (h.gain_integrable hF r i) (smul_integrable hF _ _)
  have e3 (X : ℝ) : r⁻¹ * (r / R * X) = R⁻¹ * X := by rw [← mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ hr0.ne', one_div]
  simp only [e1, e2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, source]
  rw [mul_sub r⁻¹, e3, sub_add_cancel]
  ring

private theorem source_bound (h : IsFlow M A R₀ R p j b Q μ f) (hF : IsRegularTest F B L) (r : ℝ) : |source j Q μ f R F r| ≤ (2 * m + 1) * (B * A) := by
  have hw (z : Fin m → Space) : B ≤ B * momentWeight z := le_mul_of_one_le_right hF.nonneg (one_le_momentWeight z)
  have h1 (i : Fin m) : |gain Q μ R F i r| ≤ B * A :=
    abs_integral_le_momentWeight h.weak.nonneg (h.weak.bound r) hF.nonneg fun z => (h.gain_bound hF r i z).trans (hw z)
  have h2 : |∫ᵛ z, F ((r / R) • z) ∂•(f r)| ≤ B * A := abs_integral_le_momentWeight h.forcing.nonneg (h.forcing.bound r) hF.nonneg fun z => (hF.bound _).trans (hw z)
  have h3 : |∑ i, gain Q μ R F i r| ≤ m * (B * A) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : |j r * ∑ i, gain Q μ R F i r| ≤ 2 * (m * (B * A)) := by
    rw [abs_mul, abs_of_nonneg (h.j_nonneg r)]
    exact mul_le_mul (h.j_le r) h3 (abs_nonneg _) zero_le_two
  refine (abs_add_le _ _).trans ((add_le_add h4 h2).trans_eq ?_)
  ring

end Form

private theorem dilated_form (hm : 1 ≤ m) (h : IsFlow M A R₀ R p j b Q μ f) (ν : ℝ → SignedMeasure (Fin m → Space)) {r : ℝ} (hr : r ∈ Icc R₀ R) {a : Fin m → Space}
    {q : Fin m → Space → ℝ} (hq : ∀ i, IsUnitTest (a i) (q i)) : configForm (dilated p R ν r) q = ∫ᵛ z, tupleInt q ((r / R) • z) ∂•(ν r) := by
  rw [dilated, configForm_map_dilate hm _ _ hq, h.p_eq r hr]

/-- The terms on the right side of Duhamel's formula, as a function of the centres. -/
@[expose] public def flowSource (p j : ℝ → ℝ) (Q : ℝ → Measure Space) (μ f : ℝ → SignedMeasure (Fin m → Space)) (R : ℝ) (r : ℝ) (a : Fin m → Space) : ℝ≥0∞ :=
  ENNReal.ofReal (j r) * ∑ i, (∫⁻ v, testSup (dilated p R μ r) (a + Pi.single i (-((p r / R) • v))) ∂Q r) + testSup (dilated p R f r) a

private theorem enorm_source_le (hm : 1 ≤ m) (h : IsFlow M A R₀ R p j b Q μ f) {r : ℝ} (hr : r ∈ Icc R₀ R) {a : Fin m → Space} {q : Fin m → Space → ℝ}
    (hq : ∀ i, IsUnitTest (a i) (q i)) : ‖source j Q μ f R (tupleInt q) r‖ₑ ≤ flowSource p j Q μ f R r a := by
  have := h.prob r
  unfold source flowSource
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [enorm_mul, Real.enorm_of_nonneg (h.j_nonneg r)]
    refine mul_le_mul_right ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) _
    have h1 := enorm_jump_le hm (μ r) (Q r) (r / R) i hq
    unfold gain dilated
    rwa [h.p_eq r hr]
  · rw [← h.dilated_form hm f hr hq]
    exact le_testSup _ hq

/-- **Duhamel's formula** for the forms of the dilated measures, as an inequality. The jumps enter only through the average of `s_{ν_r}` over displaced centres. -/
public theorem mild (hm : 1 ≤ m) (h : IsFlow M A R₀ R p j b Q μ f) {x : ℝ} (hx : x ∈ Icc R₀ R) {a : Fin m → Space} {q : Fin m → Space → ℝ} (hq : ∀ i, IsUnitTest (a i) (q i)) :
    ‖configForm (dilated p R μ x) q‖ₑ ≤ ENNReal.ofReal (Real.exp (flowExponent m R₀ p j b x)) *
      (testSup (dilated p R μ R₀) a + ∫⁻ r in Ioc R₀ x, ENNReal.ofReal (Real.exp (-flowExponent m R₀ p j b r) / p r) * flowSource p j Q μ f R r a) := by
  obtain ⟨B, L, hF⟩ := exists_regular_tupleInt hm hq
  let β := flowExponent m R₀ p j b
  let g : ℝ → ℝ := fun r => ∫ᵛ z, tupleInt q ((r / R) • z) ∂•(μ r)
  let S : ℝ → ℝ := source j Q μ f R (tupleInt q)
  have hsub : Icc R₀ x ⊆ Icc R₀ R := Icc_subset_Icc_right hx.2
  have hd (r : ℝ) (hr : r ∈ Icc R₀ x) : HasDerivWithinAt (fun r => Real.exp (-β r) * g r) (Real.exp (-β r) / p r * S r) (Icc R₀ x) r := by
    have h1 := (h.hasDeriv_form hm hF (hsub hr)).mono hsub
    have h2 : HasDerivWithinAt (fun r => Real.exp (-β r)) (Real.exp (-β r) * -((b r - m * j r) / p r)) (Icc R₀ x) r := (h.hasDerivAt_exponent r).neg.exp.hasDerivWithinAt
    refine (h2.fun_mul h1).congr_deriv ?_
    rw [h.p_eq r (hsub hr)]
    simp only [S]
    ring
  have hc : ContinuousOn (fun r => Real.exp (-β r) / p r) (Icc R₀ x) :=
    ((Real.continuous_exp.comp h.continuous_exponent.neg).div h.p_continuous fun r => (h.p_pos r).ne').continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have h1 := enorm_le_of_deriv (K := K * ((2 * m + 1) * (B * A))) hx.1 hd fun r hr => by
    rw [abs_mul]
    exact mul_le_mul (hK r hr) (h.source_bound hF r) (abs_nonneg _) ((norm_nonneg _).trans (hK r hr))
  have hβ : β R₀ = 0 := intervalIntegral.integral_same
  have hR₀ : R₀ ∈ Icc R₀ R := left_mem_Icc.2 h.le
  have h2 : ‖g x‖ₑ = ENNReal.ofReal (Real.exp (β x)) * ‖Real.exp (-β x) * g x‖ₑ := by
    rw [← Real.enorm_of_nonneg (Real.exp_nonneg (β x)), ← enorm_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [h.dilated_form hm μ hx hq]
  refine h2.trans_le (mul_le_mul_right (h1.trans (add_le_add ?_ ?_)) _)
  · rw [hβ, neg_zero, Real.exp_zero, one_mul]
    refine le_trans (le_of_eq ?_) (le_testSup (dilated p R μ R₀) hq)
    rw [h.dilated_form hm μ hR₀ hq]
  · refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    rw [enorm_mul, Real.enorm_of_nonneg (div_nonneg (Real.exp_nonneg _) (h.p_pos r).le)]
    exact mul_le_mul_right (h.enorm_source_le hm (hsub (Ioc_subset_Icc_self hr)) hq) _

end IsFlow

end Phi44Eps.Proofs.KernelEvolution
