module

public import Phi44Eps.Defs.S1112.SignedMeasures
public import Phi44Eps.Statements.S9.Amplitude
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Transport
import Phi44Eps.Proofs.S1112.Close.Points
import Phi44Eps.Proofs.S1112.CovarianceFlow.Signed

/-!
# Displacements of a signed measure of total mass zero

Paper `paper/phi44eps.tex`, lines 4428–4441. For a measurable set `A` of configurations let `h(z)` be the mass that `N^{⊗4}`, started from `z`, gives to `A`. Since `μ` has total mass zero,
`(N^{⊗4} * μ)(A) = ∫(h(z) - h(0)) dμ(z)`. The points of `z` are moved to the origin one after the other. The total variation of a signed measure is at most twice the supremum over `A` of the absolute value.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace ClosePoints

open CovFlow

section General

variable {X : Type*} [MeasurableSpace X]

private theorem integral_indicator_eq (D : SignedMeasure X) {A : Set X} (hA : MeasurableSet A) : ∫ᵛ x, A.indicator (fun _ => (1 : ℝ)) x ∂•D = D A := by
  have := finite_variation D
  rw [KernelNorm.integral_jordan D ((integrable_const 1).indicator hA), integral_indicator_const _ hA, integral_indicator_const _ hA, D.apply_eq_posPart_real_sub_negPart_real hA]
  simp

/-- The total variation is at most twice the supremum over the sets. -/
private theorem variation_le_two (D : SignedMeasure X) {K : ℝ≥0∞} (h : ∀ A, MeasurableSet A → ‖D A‖ₑ ≤ K) : D.variation univ ≤ 2 * K := by
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨A, -, hA, h1⟩ := D.exists_subset_lt_enorm_apply_of_lt_variation MeasurableSet.univ ha
  exact h1.trans_le (mul_le_mul_right (h A hA) 2)

end General

variable {m : ℕ} [NeZero m]

private theorem measurable_pin : Measurable (pinConfig : (Fin m → Space) → Fin m → Space) := by
  unfold pinConfig
  fun_prop

/-- The measure after the displacements, on a set `A`. -/
private theorem displaceAll_apply (N : Measure Space) [IsFiniteMeasure N] (μ : SignedMeasure (Fin m → Space)) {A : Set (Fin m → Space)} (hA : MeasurableSet A) :
    displaceAll N μ A = ∫ᵛ z, (∫ w, A.indicator (fun _ => (1 : ℝ)) (pinConfig (w + z)) ∂Measure.pi fun _ : Fin m => N) ∂•μ := by
  let Λ : Measure (Fin m → Space) := Measure.pi fun _ => N
  have hf : Measurable fun x : Fin m → Space => A.indicator (fun _ => (1 : ℝ)) (pinConfig x) := (measurable_const.indicator hA).comp measurable_pin
  have hb (x : Fin m → Space) : |A.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by by_cases h : x ∈ A <;> simp [h]
  have hF : Measurable fun p : (Fin m → Space) × (Fin m → Space) => A.indicator (fun _ => (1 : ℝ)) (pinConfig (p.1 + p.2)) := hf.comp measurable_add
  have := finite_variation μ
  have := finite_variation (signedDiff Λ 0)
  have hi (ν ν' : Measure (Fin m → Space)) [IsFiniteMeasure ν] [IsFiniteMeasure ν'] :
      Integrable (fun p : (Fin m → Space) × (Fin m → Space) => A.indicator (fun _ => (1 : ℝ)) (pinConfig (p.1 + p.2))) (ν.prod ν') := .of_bound hF.aestronglyMeasurable 1 (.of_forall fun p => hb _)
  rw [← integral_indicator_eq _ hA, displaceAll, VectorMeasure.integral_map measurable_pin (measurable_const.indicator hA).aestronglyMeasurable (vintegrable _ hf.aestronglyMeasurable fun x => hb _),
    signedConv, VectorMeasure.integral_map (by fun_prop) hf.aestronglyMeasurable (hi _ _).prod_vectorMeasure, VectorMeasure.integral_prod_smul (hi _ _)]
  have e1 : ∫ᵛ w, (∫ᵛ z, A.indicator (fun _ => (1 : ℝ)) (pinConfig (w + z)) ∂•μ) ∂•signedDiff Λ 0 = ∫ w, (∫ᵛ z, A.indicator (fun _ => (1 : ℝ)) (pinConfig (w + z)) ∂•μ) ∂Λ := by
    rw [KernelNorm.integral_signedDiff Λ 0 ?_ integrable_zero_measure, integral_zero_measure, sub_zero]
    have h1 := (hi Λ μ.toJordanDecomposition.posPart).integral_prod_left.sub (hi Λ μ.toJordanDecomposition.negPart).integral_prod_left
    refine h1.congr (.of_forall fun w => ?_)
    exact (KernelNorm.integral_jordan μ (vintegrable μ (hf.comp (measurable_const_add w)).aestronglyMeasurable fun z => hb _)).symm
  have e2 := vintegral_integral_swap μ Λ (f := fun z w => A.indicator (fun _ => (1 : ℝ)) (pinConfig (w + z))) (.of_bound (hF.comp measurable_swap).aestronglyMeasurable 1 (.of_forall fun p => hb _))
  rw [e2, ← e1]
  congr 1
  ext
  simp

/-- The bound for a general law `N` with the translation bound `T(1 + |b|/s)`. -/
theorem displaceAll_le (N : Measure Space) [IsFiniteMeasure N] {T s : ℝ} (hT0 : 0 ≤ T) (hs : 0 < s)
    (hT : ∀ (b : Space) (f : Space → ℝ), Measurable f → (∀ x, |f x| ≤ 1) → |∫ x, (f (x + b) - f x) ∂N| ≤ T * (1 + ‖b‖ / s)) (μ : SignedMeasure (Fin 4 → Space)) (hμ : μ univ = 0) :
    (displaceAll N μ).variation univ ≤ ENNReal.ofReal (8 * (T * N.real univ ^ 3)) * ∫⁻ z, ENNReal.ofReal (1 + configDiam z / s) ∂μ.variation := by
  have := finite_variation μ
  have hK : 0 ≤ 4 * (T * N.real univ ^ 3) := by positivity
  have h2 : ENNReal.ofReal (8 * (T * N.real univ ^ 3)) = 2 * ENNReal.ofReal (4 * (T * N.real univ ^ 3)) := by
    rw [show 8 * (T * N.real univ ^ 3) = 2 * (4 * (T * N.real univ ^ 3)) by ring, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [h2, mul_assoc]
  refine variation_le_two _ fun A hA => ?_
  let f : (Fin 4 → Space) → ℝ := fun x => A.indicator (fun _ => (1 : ℝ)) (pinConfig x)
  have hf : Measurable f := (measurable_const.indicator hA).comp measurable_pin
  have hb (x : Fin 4 → Space) : |f x| ≤ 1 := by by_cases h : pinConfig x ∈ A <;> simp [f, h]
  let h : (Fin 4 → Space) → ℝ := fun z => ∫ w, f (w + z) ∂Measure.pi fun _ => N
  have hF : Measurable fun p : (Fin 4 → Space) × (Fin 4 → Space) => f (p.2 + p.1) := hf.comp (measurable_snd.add measurable_fst)
  have hh : AEStronglyMeasurable h μ.variation := hF.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hhb (z : Fin 4 → Space) : |h z| ≤ 1 * (Measure.pi fun _ : Fin 4 => N).real univ :=
    norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin 4 => N) (f := fun w => f (w + z)) (.of_forall fun w => hb _)
  -- the total mass zero
  have e1 : displaceAll N μ A = ∫ᵛ z, (h z - h 0) ∂•μ := by
    rw [displaceAll_apply N μ hA, VectorMeasure.integral_fun_sub (vintegrable μ hh hhb) (integrable_const _), VectorMeasure.integral_const, hμ]
    simp [h, f]
  -- the points are moved to the origin
  have e2 (z : Fin 4 → Space) : |h z - h 0| ≤ 4 * (T * N.real univ ^ 3) * (1 + configDiam z / s) := by
    have h3 : h z = h (pinConfig z) := by
      refine integral_congr_ae (.of_forall fun w => ?_)
      simp only [f]
      congr 1
      funext i
      simp only [pinConfig, Pi.add_apply]
      abel
    have h4 := move_all (n := 3) N (pinConfig z) (T := T * (1 + configDiam z / s)) (fun i g hg hg1 => (hT _ g hg hg1).trans ?_) hf hb
    · rw [h3]
      simp only [h, add_zero]
      refine h4.trans_eq ?_
      push_cast
      ring
    · have := KernelNorm.dist_le_configDiam z i 0
      simp only [pinConfig]
      gcongr
  rw [e1]
  refine (KernelNorm.enorm_integral_le μ _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul hK, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (e2 z)

end ClosePoints

end Phi44Eps.Proofs
